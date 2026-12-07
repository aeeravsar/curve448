//! X448 scalar multiplication and Diffie-Hellman key agreement (RFC 7748).

use core::fmt;
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

use crate::FieldElement;

/// The little-endian encoding of the X448 basepoint's u-coordinate, `5`.
pub const X448_BASEPOINT_BYTES: [u8; 56] = {
    let mut bytes = [0; 56];
    bytes[0] = 5;
    bytes
};

/// A Montgomery u-coordinate encoded as 56 little-endian bytes.
///
/// Equality compares the stored bytes. Scalar multiplication interprets them
/// modulo the field prime.
#[derive(Clone, Copy, Zeroize)]
pub struct MontgomeryPoint(pub [u8; 56]);

impl MontgomeryPoint {
    /// Clamps the scalar and multiplies this point by it using X448.
    pub fn mul_clamped(&self, scalar: &[u8; 56]) -> Self {
        Self(x448(scalar, &self.0))
    }
}

impl fmt::Debug for MontgomeryPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("MontgomeryPoint(..)")
    }
}

impl ConstantTimeEq for MontgomeryPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for MontgomeryPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 56];
        let mut i = 0;
        while i < 56 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl PartialEq for MontgomeryPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for MontgomeryPoint {}

/// Performs the differential addition and doubling in RFC 7748 §5.
/// Returns the updated projective coordinates `(x2, z2, x3, z3)`.
pub(crate) fn ladder_step(
    x1: &FieldElement,
    x2: &FieldElement,
    z2: &FieldElement,
    x3: &FieldElement,
    z3: &FieldElement,
) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
    let a = x2 + z2;
    let aa = a.square();
    let b = x2 - z2;
    let bb = b.square();
    let e = aa - bb;
    let c = x3 + z3;
    let d = x3 - z3;
    let da = d * a;
    let cb = c * b;
    let x3 = (da + cb).square();
    let z3 = x1 * (da - cb).square();
    let x2 = aa * bb;
    let z2 = e * (aa + e.mul_small(39081));
    (x2, z2, x3, z3)
}

/// Computes RFC 7748 X448 and returns the canonical little-endian u-coordinate.
///
/// The scalar is clamped internally, and `u` is decoded modulo the field prime.
/// Use [`diffie_hellman`] when the all-zero result must be rejected.
pub fn x448(scalar: &[u8; 56], u: &[u8; 56]) -> [u8; 56] {
    let mut k = *scalar;
    k[0] &= 252;
    k[55] |= 128;

    let x1 = FieldElement::from_bytes_mod_p(u);
    let clamped = &k;
    let (mut x2, mut z2) = (FieldElement::ONE, FieldElement::ZERO);
    let (mut x3, mut z3) = (x1, FieldElement::ONE);
    let mut swap = 0;

    let mut t = 448;
    while t != 0 {
        t -= 1;
        let bit = (clamped[t / 8] >> (t % 8)) & 1;
        swap ^= bit;
        let choice = Choice::from(swap);
        FieldElement::conditional_swap(&mut x2, &mut x3, choice);
        FieldElement::conditional_swap(&mut z2, &mut z3, choice);
        swap = bit;

        (x2, z2, x3, z3) = ladder_step(&x1, &x2, &z2, &x3, &z3);
    }

    k.zeroize();
    let choice = Choice::from(swap);
    FieldElement::conditional_swap(&mut x2, &mut x3, choice);
    FieldElement::conditional_swap(&mut z2, &mut z3, choice);
    (x2 * z2.invert()).to_bytes()
}

/// Computes X448 with the standard basepoint.
pub fn x448_base(scalar: &[u8; 56]) -> [u8; 56] {
    x448(scalar, &X448_BASEPOINT_BYTES)
}

/// An X448 Diffie-Hellman shared secret with constant-time equality and redacted `Debug`.
#[derive(Clone, Copy, Zeroize)]
pub struct SharedSecret([u8; 56]);

impl SharedSecret {
    /// Borrows the 56-byte shared secret.
    pub const fn as_bytes(&self) -> &[u8; 56] {
        &self.0
    }

    /// Returns a copy of the 56-byte shared secret.
    pub const fn to_bytes(&self) -> [u8; 56] {
        self.0
    }
}

impl fmt::Debug for SharedSecret {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("SharedSecret(..)")
    }
}

impl ConstantTimeEq for SharedSecret {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for SharedSecret {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut bytes = [0; 56];
        let mut i = 0;
        while i < 56 {
            bytes[i] = u8::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(bytes)
    }
}

impl PartialEq for SharedSecret {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for SharedSecret {}

/// Computes an X448 shared secret and rejects an all-zero result in constant time.
pub fn diffie_hellman(secret: &[u8; 56], peer_public: &MontgomeryPoint) -> CtOption<SharedSecret> {
    let shared = Zeroizing::new(x448(secret, &peer_public.0));
    CtOption::new(SharedSecret(*shared), !shared.ct_eq(&[0; 56]))
}

impl core::hash::Hash for MontgomeryPoint {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for MontgomeryPoint {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}
