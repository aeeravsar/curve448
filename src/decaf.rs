//! The Decaf448 prime-order group (RFC 9496 §5).

use crate::edwards::{self, EdwardsRepresentative};
use crate::{EdwardsPoint, FieldElement, Scalar};
use core::{
    fmt,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::Zeroize;

// RFC 9496 §5.1. The Edwards parameter D is -MINUS_D in the field.
const MINUS_D: u32 = 39081;
const ONE_MINUS_D: u32 = 1 + MINUS_D;
const ONE_MINUS_TWO_D: u32 = 1 + 2 * MINUS_D;
const SQRT_MINUS_D: FieldElement = FieldElement([
    0x42_ef0f_4557_2736,
    0x7b_f6aa_20ce_5296,
    0xf4_fd6e_ded2_6033,
    0x96_8c14_ba83_9a66,
    0xb8_d54b_64a2_d780,
    0x6a_a0a1_f1a7_b8a5,
    0x68_3bf6_8d72_2fa2,
    0x22_d962_fbeb_24f7,
]);
const INVSQRT_MINUS_D: FieldElement = FieldElement([
    0xaf_bb5e_b878_682c,
    0x24_79f1_9e94_f353,
    0xe2_c21f_ba15_efbb,
    0x28_a652_1abe_707e,
    0x5b_27a7_d6ba_56f1,
    0xc8_075a_9095_0c3a,
    0x57_902b_e35a_0bca,
    0x6e_f406_52e2_22c0,
]);

/// An element of the Decaf448 prime-order group.
#[derive(Clone, Copy)]
pub struct DecafPoint(pub(crate) EdwardsPoint);

/// A 56-byte RFC 9496 encoding of a Decaf448 element.
#[derive(Clone, Copy, Debug, Zeroize)]
pub struct CompressedDecaf(pub [u8; 56]);

impl DecafPoint {
    /// The identity element.
    pub const IDENTITY: Self = Self(EdwardsPoint::IDENTITY);

    /// The canonical generator, represented by the doubled Edwards448 basepoint.
    pub const GENERATOR: Self = Self(EdwardsPoint {
        x: FieldElement([
            0x7f_5dae_700d_c16e,
            0x50_03c7_055d_8e54,
            0xfb_26bf_247f_b16a,
            0x48_5fca_6726_9e5f,
            0xaf_c1ad_dc67_941a,
            0xf5_5804_14b9_8061,
            0x8e_5774_a854_7dcf,
            0x5c_fb4b_fec7_0304,
        ]),
        y: FieldElement([
            0x90_779c_1b7e_4db2,
            0x0f_9b54_af7a_4b7f,
            0x4e_dc98_72d1_935b,
            0x74_af81_d0d4_3a07,
            0x61_22b6_888b_4016,
            0x59_c786_f5cf_2bc0,
            0xe5_6bd5_5470_5956,
            0x0b_8d40_b356_a2dd,
        ]),
        z: FieldElement([
            0x13_1c98_078b_f588,
            0x6f_ff0c_1d8c_bb57,
            0x85_7b19_e580_d379,
            0x22_3f1e_3f5b_8e9a,
            0xca_81c6_5bb1_589e,
            0x3f_f9db_86ba_082c,
            0x4a_036e_3c00_df9d,
            0xa4_8fdf_84f3_d9bd,
        ]),
    });

    /// Returns the canonical encoding of this element.
    pub fn compress(&self) -> CompressedDecaf {
        let (x0, _, z0, t0) = self.0.to_extended();
        let u1 = (x0 + t0) * (x0 - t0);
        let (_, invsqrt) = FieldElement::sqrt_ratio_m1(
            &FieldElement::ONE,
            &(u1 * x0.square()).mul_small(ONE_MINUS_D),
        );
        let ratio = (invsqrt * u1 * SQRT_MINUS_D).ct_abs();
        let u2 = INVSQRT_MINUS_D * ratio * z0 - t0;
        let s = (invsqrt * x0 * u2).mul_small(ONE_MINUS_D).ct_abs();
        CompressedDecaf(s.to_bytes())
    }

    /// Derives a group element from 112 uniformly distributed bytes.
    pub fn from_uniform_bytes(bytes: &[u8; 112]) -> Self {
        let mut first = [0; 56];
        let mut second = [0; 56];
        let mut i = 0;
        while i < 56 {
            first[i] = bytes[i];
            second[i] = bytes[56 + i];
            i += 1;
        }
        Self::map(&first) + Self::map(&second)
    }

    fn map(bytes: &[u8; 56]) -> Self {
        let t = FieldElement::from_bytes_mod_p(bytes);
        let r = -t.square();
        let r_plus_one = r + FieldElement::ONE;
        let r_minus_one = r - FieldElement::ONE;
        let u0 = -r_minus_one.mul_small(MINUS_D);
        let u1 = (u0 + FieldElement::ONE) * (u0 - r);
        let (was_square, v) = FieldElement::sqrt_ratio_m1(
            &FieldElement::from_u64(u64::from(ONE_MINUS_TWO_D)),
            &(r_plus_one * u1),
        );
        let v_prime = FieldElement::conditional_select(&(t * v), &v, was_square);
        let sgn = FieldElement::conditional_select(
            &FieldElement::MINUS_ONE,
            &FieldElement::ONE,
            was_square,
        );
        let s = v_prime * r_plus_one;
        let ss = s.square();
        let w0 = s.ct_abs().mul_small(2);
        let w1 = ss + FieldElement::ONE;
        let w2 = ss - FieldElement::ONE;
        let w3 = (v_prime * s * r_minus_one).mul_small(ONE_MINUS_TWO_D) + sgn;
        Self(EdwardsPoint::from_extended(
            w0 * w3,
            w2 * w1,
            w1 * w3,
            w0 * w2,
        ))
    }

    /// Adds two group elements.
    pub fn add(&self, rhs: &Self) -> Self {
        Self(EdwardsPoint::add(&self.0, &rhs.0))
    }

    /// Subtracts another group element from this one.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self(EdwardsPoint::sub(&self.0, &rhs.0))
    }

    /// Doubles this group element.
    pub fn double(&self) -> Self {
        Self(self.0.double())
    }

    /// Returns the additive inverse of this element.
    pub fn neg(&self) -> Self {
        Self(-self.0)
    }

    /// Multiplies this element by a scalar.
    pub fn mul_scalar(&self, scalar: &Scalar) -> Self {
        Self(self.0.mul_scalar(scalar))
    }

    /// Multiplies the canonical generator by a scalar in constant time.
    pub fn mul_base(scalar: &Scalar) -> Self {
        Self(EdwardsPoint::mul_base(scalar).double())
    }

    /// Computes `[a]a_point + [b]GENERATOR` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        Self(EdwardsPoint::vartime_double_scalar_mul_basepoint(
            a,
            &a_point.0,
            &(b + b),
        ))
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty
    /// slices. Use this only with public scalars and points.
    pub fn vartime_multiscalar_mul(scalars: &[Scalar], points: &[Self]) -> Option<Self> {
        edwards::vartime_multiscalar_mul(scalars, points).map(Self)
    }
}

impl EdwardsRepresentative for DecafPoint {
    fn as_edwards(&self) -> &EdwardsPoint {
        &self.0
    }
}

impl CompressedDecaf {
    /// Copies a 56-byte encoding from a slice. Use `decompress` to validate it.
    pub fn from_slice(bytes: &[u8]) -> Option<Self> {
        <[u8; 56]>::try_from(bytes).ok().map(Self)
    }

    /// Borrows the encoded bytes.
    pub const fn as_bytes(&self) -> &[u8; 56] {
        &self.0
    }

    /// Returns the encoded bytes.
    pub const fn to_bytes(&self) -> [u8; 56] {
        self.0
    }

    /// Decodes a canonical RFC 9496 Decaf448 encoding.
    pub fn decompress(&self) -> CtOption<DecafPoint> {
        let s = FieldElement::from_bytes_canonical(&self.0);
        let canonical = s.is_some();
        let s = s.unwrap_or(FieldElement::ZERO);
        let ss = s.square();
        let u1 = FieldElement::ONE + ss;
        let u1_squared = u1.square();
        let u2 = u1_squared + ss.mul_small(4 * MINUS_D);
        let (was_square, invsqrt) =
            FieldElement::sqrt_ratio_m1(&FieldElement::ONE, &(u2 * u1_squared));
        let u3 = (s.mul_small(2) * invsqrt * u1 * SQRT_MINUS_D).ct_abs();
        let x = u3 * invsqrt * u2 * INVSQRT_MINUS_D;
        let y = (FieldElement::ONE - ss) * invsqrt * u1;
        let t = x * y;
        let point = DecafPoint(EdwardsPoint::from_extended(x, y, FieldElement::ONE, t));
        let valid = canonical & !s.is_negative() & was_square;
        CtOption::new(
            DecafPoint::conditional_select(&DecafPoint::IDENTITY, &point, valid),
            valid,
        )
    }
}

impl ConstantTimeEq for CompressedDecaf {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.as_slice().ct_eq(other.0.as_slice())
    }
}

impl PartialEq for CompressedDecaf {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for CompressedDecaf {}

impl ConditionallySelectable for CompressedDecaf {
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

impl fmt::Debug for DecafPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("DecafPoint(..)")
    }
}

impl Zeroize for DecafPoint {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

impl ConditionallySelectable for DecafPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self(EdwardsPoint::conditional_select(&a.0, &b.0, choice))
    }
}

impl ConstantTimeEq for DecafPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        (self.0.x * other.0.y).ct_eq(&(self.0.y * other.0.x))
    }
}

impl PartialEq for DecafPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for DecafPoint {}

impl Default for DecafPoint {
    fn default() -> Self {
        Self::IDENTITY
    }
}

impl Neg for &DecafPoint {
    type Output = DecafPoint;

    fn neg(self) -> Self::Output {
        DecafPoint::neg(self)
    }
}

impl Neg for DecafPoint {
    type Output = Self;

    fn neg(self) -> Self::Output {
        DecafPoint::neg(&self)
    }
}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $rhs:ty, $operation:path) => {
        impl $trait<&$rhs> for &DecafPoint {
            type Output = DecafPoint;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(self, rhs)
            }
        }

        impl $trait<$rhs> for DecafPoint {
            type Output = Self;

            fn $method(self, rhs: $rhs) -> Self::Output {
                $operation(&self, &rhs)
            }
        }

        impl $trait<&$rhs> for DecafPoint {
            type Output = Self;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(&self, rhs)
            }
        }

        impl $trait<$rhs> for &DecafPoint {
            type Output = DecafPoint;

            fn $method(self, rhs: $rhs) -> Self::Output {
                $operation(self, &rhs)
            }
        }

        impl $assign_trait<$rhs> for DecafPoint {
            fn $assign_method(&mut self, rhs: $rhs) {
                *self = $operation(self, &rhs);
            }
        }

        impl $assign_trait<&$rhs> for DecafPoint {
            fn $assign_method(&mut self, rhs: &$rhs) {
                *self = $operation(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign, DecafPoint, DecafPoint::add);
impl_binop!(Sub, sub, SubAssign, sub_assign, DecafPoint, DecafPoint::sub);
impl_binop!(
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    DecafPoint::mul_scalar
);

impl core::hash::Hash for CompressedDecaf {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for CompressedDecaf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl core::iter::Sum for DecafPoint {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::IDENTITY, |acc, item| acc + item)
    }
}

impl<'a> core::iter::Sum<&'a Self> for DecafPoint {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::IDENTITY, |acc, item| acc + item)
    }
}
