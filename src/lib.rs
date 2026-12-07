#![no_std]
#![forbid(unsafe_code)]
#![warn(missing_docs)]

//! A `no_std`, zero-`unsafe` Rust implementation of X448 (RFC 7748),
//! Ed448 (RFC 8032), and Decaf448 (RFC 9496), formally verified in Lean 4.
//!
//! # Examples
//!
//! ## X448 key agreement
//!
//! ```
//! use curve448::{MontgomeryPoint, diffie_hellman, x448_base};
//!
//! let alice_secret = [0x11u8; 56];
//! let bob_secret = [0x22u8; 56];
//! let alice_public = MontgomeryPoint(x448_base(&alice_secret));
//! let bob_public = MontgomeryPoint(x448_base(&bob_secret));
//!
//! let alice_shared = diffie_hellman(&alice_secret, &bob_public).unwrap();
//! let bob_shared = diffie_hellman(&bob_secret, &alice_public).unwrap();
//! assert_eq!(alice_shared, bob_shared);
//! ```
//!
//! ## Decaf448 prime-order group and multi-scalar multiplication
//!
//! ```
//! use curve448::{DecafPoint, FieldElement, Scalar};
//!
//! let point = DecafPoint::from_uniform_bytes(&[0x42u8; 112]);
//! let scalar = Scalar::from_u64(7);
//! let encoded = (point * scalar).compress();
//! let decoded = encoded.decompress().unwrap();
//! assert_eq!(decoded, point * scalar);
//!
//! let sum = DecafPoint::vartime_multiscalar_mul(
//!     &[Scalar::from_u64(3), scalar],
//!     &[DecafPoint::GENERATOR, point],
//! ).unwrap();
//! assert_eq!(sum, DecafPoint::mul_base(&Scalar::from_u64(3)) + point * scalar);
//!
//! let mut values = [FieldElement::from_u64(5), FieldElement::ZERO, FieldElement::from_u64(9)];
//! FieldElement::batch_invert(&mut values);
//! assert_eq!(values[0] * FieldElement::from_u64(5), FieldElement::ONE);
//! assert_eq!(values[1], FieldElement::ZERO);
//! ```
//!
//! ## Ed448 signatures
//!
//! ```
//! use curve448::ed448::SigningKey;
//!
//! let key = SigningKey::from_bytes(&[0x33u8; 57]);
//! let vk = key.verifying_key();
//! let sig = key.sign(b"curve448");
//! assert!(vk.verify_strict(b"curve448", &sig).is_ok());
//! ```

pub mod decaf;
pub mod ed448;
pub mod edwards;
pub mod field;
pub mod montgomery;
pub mod scalar;
pub(crate) mod shake256;

pub use decaf::{CompressedDecaf, DecafPoint};
pub use edwards::{CompressedEdwardsY, EdwardsPoint};
pub use field::FieldElement;
pub use montgomery::{
    MontgomeryPoint, SharedSecret, X448_BASEPOINT_BYTES, diffie_hellman, x448, x448_base,
};
pub use scalar::Scalar;
