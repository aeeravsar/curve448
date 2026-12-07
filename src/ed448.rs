//! RFC 8032 Ed448 and Ed448ph signatures.

use crate::{CompressedEdwardsY, EdwardsPoint, Scalar, shake256::Shake256};
use core::fmt;
use subtle::ConstantTimeEq;
use zeroize::{ZeroizeOnDrop, Zeroizing};

/// A 57-byte Ed448 seed that is zeroized on drop.
#[derive(ZeroizeOnDrop)]
pub struct SigningKey([u8; 57]);

/// A canonically encoded Ed448 public key and its decoded curve point.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VerifyingKey {
    point: EdwardsPoint,
    bytes: [u8; 57],
}

/// A 114-byte Ed448 or Ed448ph signature encoding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
pub struct Signature([u8; 114]);

/// An error encountered when signing or verifying.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The signature encoding is malformed or fails verification.
    InvalidSignature,
    /// The public key encoding is non-canonical or fails strict subgroup checks.
    InvalidPublicKey,
    /// The context byte slice exceeds the RFC 8032 maximum of 255 bytes.
    ContextTooLong,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::InvalidSignature => "invalid Ed448 signature",
            Self::InvalidPublicKey => "invalid Ed448 public key",
            Self::ContextTooLong => "Ed448 context exceeds 255 bytes",
        })
    }
}

impl core::error::Error for Error {}

impl fmt::Debug for SigningKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SigningKey(..)")
    }
}

impl SigningKey {
    /// Creates a signing key from a 57-byte seed.
    pub const fn from_bytes(seed: &[u8; 57]) -> Self {
        Self(*seed)
    }

    /// Returns a copy of the secret seed.
    pub const fn to_bytes(&self) -> [u8; 57] {
        self.0
    }

    /// Derives the public key corresponding to this seed.
    pub fn verifying_key(&self) -> VerifyingKey {
        let (secret_scalar, _) = self.expand();
        public_key_from_scalar(&secret_scalar)
    }

    /// Signs a message in Ed448 mode with an empty context.
    pub fn sign(&self, message: &[u8]) -> Signature {
        self.sign_inner(message, dom4_unchecked(0, 0, &[]))
    }

    /// Signs a message in Ed448 mode with a context of at most 255 bytes.
    pub fn sign_with_context(&self, message: &[u8], context: &[u8]) -> Result<Signature, Error> {
        Ok(self.sign_inner(message, dom4(0, context)?))
    }

    /// Signs a message in Ed448ph mode, prehashing it with SHAKE256 to 64 bytes.
    pub fn sign_prehashed(&self, message: &[u8], context: &[u8]) -> Result<Signature, Error> {
        let dom = dom4(1, context)?;
        let prehash = prehash(message);
        Ok(self.sign_inner(&prehash, dom))
    }

    fn expand(&self) -> (Zeroizing<Scalar>, Zeroizing<[u8; 57]>) {
        let mut state = Shake256::new();
        state.update(&self.0);
        let mut hash = Zeroizing::new([0u8; 114]);
        state.finalize_into(&mut hash);
        expand_seed_hash(&mut hash)
    }

    fn sign_inner(&self, message: &[u8], dom: Shake256) -> Signature {
        let (secret_scalar, prefix) = self.expand();
        let public = public_key_from_scalar(&secret_scalar).bytes;
        let mut nonce = dom.clone();
        nonce.update(&*prefix);
        nonce.update(message);
        let mut nonce_hash = Zeroizing::new([0u8; 114]);
        nonce.finalize_into(&mut nonce_hash);
        let r = Zeroizing::new(Scalar::from_bytes_mod_order_114(&nonce_hash));
        let encoded_r = EdwardsPoint::mul_base(&r).compress().0;
        let k = challenge(dom, &encoded_r, &public, message);
        assemble_signature(&encoded_r, &r, &k, &secret_scalar)
    }
}

impl VerifyingKey {
    /// Decodes a canonical Edwards448 public key. Small-order keys are
    /// permitted by this decoder and rejected by [`Self::verify_strict`].
    pub fn from_bytes(bytes: &[u8; 57]) -> Result<Self, Error> {
        let point = Option::<EdwardsPoint>::from(CompressedEdwardsY(*bytes).decompress())
            .ok_or(Error::InvalidPublicKey)?;
        Ok(Self {
            point,
            bytes: *bytes,
        })
    }

    /// Returns the canonical 57-byte public key encoding.
    pub const fn to_bytes(&self) -> [u8; 57] {
        self.bytes
    }

    /// Verifies an Ed448 signature with the RFC 8032 cofactored equation.
    ///
    /// Verification runs in variable time with respect to the public verification transcript.
    pub fn verify(&self, message: &[u8], signature: &Signature) -> Result<(), Error> {
        self.verify_inner(message, signature, dom4_unchecked(0, 0, &[]), false)
    }

    /// Verifies an Ed448 signature with the cofactored equation and a context
    /// of at most 255 bytes.
    ///
    /// Verification runs in variable time with respect to the public verification transcript.
    pub fn verify_with_context(
        &self,
        message: &[u8],
        context: &[u8],
        signature: &Signature,
    ) -> Result<(), Error> {
        self.verify_inner(message, signature, dom4(0, context)?, false)
    }

    /// Verifies an Ed448ph signature, prehashing the message with SHAKE256 to 64 bytes.
    ///
    /// Verification runs in variable time with respect to the public verification transcript.
    pub fn verify_prehashed(
        &self,
        message: &[u8],
        context: &[u8],
        signature: &Signature,
    ) -> Result<(), Error> {
        let dom = dom4(1, context)?;
        let prehash = prehash(message);
        self.verify_inner(&prehash, signature, dom, false)
    }

    /// Verifies an Ed448 signature with an empty context and the cofactorless
    /// equation. Rejects the identity and any public key with a nontrivial
    /// torsion component (small-order or mixed-order).
    ///
    /// Verification runs in variable time with respect to the public verification transcript.
    pub fn verify_strict(&self, message: &[u8], signature: &Signature) -> Result<(), Error> {
        self.verify_inner(message, signature, dom4_unchecked(0, 0, &[]), true)
    }

    fn verify_inner(
        &self,
        message: &[u8],
        signature: &Signature,
        dom: Shake256,
        strict: bool,
    ) -> Result<(), Error> {
        if strict && !self.is_strict_key() {
            return Err(Error::InvalidPublicKey);
        }

        let (encoded_r, r, s) = decode_signature(signature)?;
        let k = challenge(dom, &encoded_r, &self.bytes, message);
        verify_equation(&self.point, &r, &s, &k, strict)
    }

    /// Returns whether this key is a non-identity point in the prime-order subgroup.
    pub fn is_strict_key(&self) -> bool {
        !bool::from(self.point.ct_eq(&EdwardsPoint::IDENTITY) | !self.point.is_torsion_free())
    }
}

impl Signature {
    /// Wraps a signature encoding. Verification checks both encoded components.
    pub const fn from_bytes(bytes: &[u8; 114]) -> Self {
        Self(*bytes)
    }

    /// Returns the 114-byte signature encoding.
    pub const fn to_bytes(&self) -> [u8; 114] {
        self.0
    }
}

pub(crate) fn expand_seed_hash(hash: &mut [u8; 114]) -> (Zeroizing<Scalar>, Zeroizing<[u8; 57]>) {
    hash[0] &= 0xfc;
    hash[55] |= 0x80;
    hash[56] = 0;
    let mut pruned = Zeroizing::new([0; 56]);
    let mut prefix = Zeroizing::new([0; 57]);
    split_seed_hash(hash, &mut pruned, &mut prefix);
    // The basepoint has order q, so reducing the pruned integer preserves [s]B.
    let scalar = Zeroizing::new(Scalar::from_bytes_mod_order(&pruned));
    (scalar, prefix)
}

fn split_seed_hash(hash: &[u8; 114], pruned: &mut [u8; 56], prefix: &mut [u8; 57]) {
    let mut i = 0;
    while i < 56 {
        pruned[i] = hash[i];
        prefix[i] = hash[57 + i];
        i += 1;
    }
    prefix[56] = hash[113];
}

pub(crate) fn public_key_from_scalar(scalar: &Scalar) -> VerifyingKey {
    let point = EdwardsPoint::mul_base(scalar);
    VerifyingKey {
        point,
        bytes: point.compress().0,
    }
}

pub(crate) fn assemble_signature(
    encoded_r: &[u8; 57],
    r: &Scalar,
    k: &Scalar,
    secret_scalar: &Scalar,
) -> Signature {
    let encoded_s = (r + k * secret_scalar).to_bytes();
    let mut bytes = [0; 114];
    let mut i = 0;
    while i < 56 {
        bytes[i] = encoded_r[i];
        bytes[57 + i] = encoded_s[i];
        i += 1;
    }
    bytes[56] = encoded_r[56];
    Signature(bytes)
}

pub(crate) fn decode_signature(
    signature: &Signature,
) -> Result<([u8; 57], EdwardsPoint, Scalar), Error> {
    let mut encoded_r = [0; 57];
    let mut encoded_s = [0; 56];
    let mut i = 0;
    while i < 56 {
        encoded_r[i] = signature.0[i];
        encoded_s[i] = signature.0[57 + i];
        i += 1;
    }
    encoded_r[56] = signature.0[56];
    let r = Option::<EdwardsPoint>::from(CompressedEdwardsY(encoded_r).decompress())
        .ok_or(Error::InvalidSignature)?;
    if signature.0[113] != 0 {
        return Err(Error::InvalidSignature);
    }
    let s = Option::<Scalar>::from(Scalar::from_canonical_bytes(&encoded_s))
        .ok_or(Error::InvalidSignature)?;
    Ok((encoded_r, r, s))
}

pub(crate) fn verify_equation(
    public: &EdwardsPoint,
    r: &EdwardsPoint,
    s: &Scalar,
    k: &Scalar,
    strict: bool,
) -> Result<(), Error> {
    // All inputs are public. Negating public computes -[k]public + [s]B - r
    // exactly for every curve point, including torsion and mixed-order keys.
    let difference = EdwardsPoint::vartime_double_scalar_mul_basepoint(k, &-*public, s) - r;
    let difference = if strict {
        difference
    } else {
        difference.mul_by_cofactor()
    };
    if difference == EdwardsPoint::IDENTITY {
        Ok(())
    } else {
        Err(Error::InvalidSignature)
    }
}

fn dom4(phflag: u8, context: &[u8]) -> Result<Shake256, Error> {
    if context.len() > u8::MAX as usize {
        return Err(Error::ContextTooLong);
    }
    Ok(dom4_unchecked(phflag, context.len() as u8, context))
}

fn dom4_unchecked(phflag: u8, length: u8, context: &[u8]) -> Shake256 {
    let mut dom = Shake256::new();
    dom.update(b"SigEd448");
    dom.update(&[phflag, length]);
    dom.update(context);
    dom
}

fn prehash(message: &[u8]) -> [u8; 64] {
    let mut state = Shake256::new();
    state.update(message);
    let mut output = [0; 64];
    state.finalize_into(&mut output);
    output
}

fn challenge(mut dom: Shake256, r: &[u8; 57], public: &[u8; 57], message: &[u8]) -> Scalar {
    dom.update(r);
    dom.update(public);
    dom.update(message);
    let mut output = [0; 114];
    dom.finalize_into(&mut output);
    Scalar::from_bytes_mod_order_114(&output)
}

impl core::hash::Hash for VerifyingKey {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.bytes.hash(state);
    }
}

impl AsRef<[u8]> for VerifyingKey {
    fn as_ref(&self) -> &[u8] {
        &self.bytes
    }
}

impl AsRef<[u8]> for Signature {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
