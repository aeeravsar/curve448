//! Arithmetic modulo the Curve448 prime subgroup order.

use core::fmt;
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

const Q: [u64; 7] = [
    0x2378_c292_ab58_44f3,
    0x216c_c272_8dc5_8f55,
    0xc44e_db49_aed6_3690,
    0xffff_ffff_7cca_23e9,
    0xffff_ffff_ffff_ffff,
    0xffff_ffff_ffff_ffff,
    0x3fff_ffff_ffff_ffff,
];
const Q_MINUS_ONE: [u64; 7] = {
    let mut limbs = Q;
    limbs[0] -= 1;
    limbs
};
const Q_MINUS_TWO: [u64; 7] = {
    let mut limbs = Q;
    limbs[0] -= 2;
    limbs
};
const C: [u64; 7] = [
    0xdc87_3d6d_54a7_bb0d,
    0xde93_3d8d_723a_70aa,
    0x3bb1_24b6_5129_c96f,
    0x0000_0000_8335_dc16,
    0,
    0,
    0,
];
const FOUR_C: [u64; 4] = [
    0x721c_f5b5_529e_ec34,
    0x7a4c_f635_c8e9_c2ab,
    0xeec4_92d9_44a7_25bf,
    0x0000_0002_0cd7_7058,
];
const MASK_62: u64 = (1 << 62) - 1;

/// A canonical integer in `[0, q)` stored as seven little-endian limbs.
#[derive(Clone, Copy, Zeroize)]
pub struct Scalar(pub(crate) [u64; 7]);

impl Scalar {
    /// The additive identity `0`.
    pub const ZERO: Self = Self::from_u64(0);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The scalar `-1 mod q` (`q - 1`).
    pub const MINUS_ONE: Self = Self(Q_MINUS_ONE);

    /// Constructs a canonical scalar from a 64-bit unsigned integer.
    pub const fn from_u64(value: u64) -> Self {
        Self([value, 0, 0, 0, 0, 0, 0])
    }

    /// Encodes the canonical value as 56 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 56] {
        let mut bytes = [0; 56];
        let mut i = 0;
        while i < 7 {
            let word = self.0[i].to_le_bytes();
            let mut j = 0;
            while j < 8 {
                bytes[8 * i + j] = word[j];
                j += 1;
            }
            i += 1;
        }
        bytes
    }

    /// Decodes a 56-byte little-endian integer if its value is below `q`.
    pub fn from_canonical_bytes(bytes: &[u8; 56]) -> CtOption<Self> {
        let mut limbs = unpack::<7, 7, 56>(bytes);
        let (_, valid) = sub_limbs(&limbs, &Q);
        let mut i = 0;
        while i < 7 {
            limbs[i] = u64::conditional_select(&0, &limbs[i], valid);
            i += 1;
        }
        CtOption::new(Self(limbs), valid)
    }

    /// Reduces a 56-byte little-endian integer modulo `q`.
    pub fn from_bytes_mod_order(bytes: &[u8; 56]) -> Self {
        let limbs = Zeroizing::new(unpack::<15, 7, 56>(bytes));
        reduce_wide(&limbs)
    }

    /// Reduces a 112-byte little-endian integer modulo `q`.
    pub fn from_bytes_mod_order_wide(bytes: &[u8; 112]) -> Self {
        let limbs = Zeroizing::new(unpack::<15, 14, 112>(bytes));
        reduce_wide(&limbs)
    }

    /// Reduces a 114-byte little-endian integer modulo `q`.
    pub fn from_bytes_mod_order_114(bytes: &[u8; 114]) -> Self {
        let mut limbs = Zeroizing::new(unpack::<15, 14, 114>(bytes));
        limbs[14] = u64::from(u16::from_le_bytes([bytes[112], bytes[113]]));
        reduce_wide(&limbs)
    }

    /// Returns `self + rhs mod q`.
    pub fn add(&self, rhs: &Self) -> Self {
        // The sum is below 2q, so it fits in seven limbs.
        Self(subtract_q(&add_limbs(&self.0, &rhs.0)))
    }

    /// Returns `self - rhs mod q`.
    pub fn sub(&self, rhs: &Self) -> Self {
        let (difference, borrow) = sub_limbs(&self.0, &rhs.0);
        let mut correction = [0; 7];
        let mut i = 0;
        while i < 7 {
            correction[i] = u64::conditional_select(&0, &Q[i], borrow);
            i += 1;
        }
        // On borrow the correction wraps away the implicit 2^448.
        Self(add_limbs(&difference, &correction))
    }

    /// Returns `self * rhs mod q`.
    pub fn mul(&self, rhs: &Self) -> Self {
        // The 14-limb product is zero-extended to 15 limbs.
        let mut product = schoolbook_mul::<7, 7, 15, 0, 7>(&self.0, &rhs.0);
        let result = reduce_wide(&product);
        Zeroize::zeroize(&mut product);
        result
    }

    /// Returns `-self mod q`.
    pub fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Computes `self^(q - 2) mod q`, with zero mapping to zero.
    pub fn invert(&self) -> Self {
        let mut result = Self::ONE;
        let mut i = 446;
        while i != 0 {
            i -= 1;
            result = result.mul(&result);
            // The exponent and bit index are public constants.
            if (Q_MINUS_TWO[i / 64] >> (i % 64)) & 1 == 1 {
                result = result.mul(self);
            }
        }
        result
    }

    /// Returns whether this scalar equals zero.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the bit at public index `i`, with bit zero the least significant.
    /// Indices at or above 446 return zero.
    pub fn bit(&self, i: usize) -> Choice {
        let limb = self.0.get(i / 64).copied().unwrap_or(0);
        Choice::from(((limb >> (i % 64)) & 1) as u8)
    }
}

fn unpack<const N: usize, const WORDS: usize, const BYTES: usize>(bytes: &[u8; BYTES]) -> [u64; N] {
    let mut limbs = [0; N];
    let mut i = 0;
    while i < WORDS {
        let j = 8 * i;
        limbs[i] = u64::from_le_bytes([
            bytes[j],
            bytes[j + 1],
            bytes[j + 2],
            bytes[j + 3],
            bytes[j + 4],
            bytes[j + 5],
            bytes[j + 6],
            bytes[j + 7],
        ]);
        i += 1;
    }
    limbs
}

fn adc(a: u64, b: u64, carry: &mut u64) -> u64 {
    let sum = u128::from(a) + u128::from(b) + u128::from(*carry);
    *carry = (sum >> 64) as u64;
    sum as u64
}

fn add_limbs(a: &[u64; 7], b: &[u64; 7]) -> [u64; 7] {
    let mut carry = 0;
    let mut sum = [0; 7];
    let mut i = 0;
    while i < 7 {
        sum[i] = adc(a[i], b[i], &mut carry);
        i += 1;
    }
    sum
}

fn sub_limbs(a: &[u64; 7], b: &[u64; 7]) -> ([u64; 7], Choice) {
    let mut borrow = false;
    let mut difference = [0; 7];
    let mut i = 0;
    while i < 7 {
        let (limb, borrow_b) = a[i].overflowing_sub(b[i]);
        let (limb, borrow_in) = limb.overflowing_sub(u64::from(borrow));
        borrow = borrow_b | borrow_in;
        difference[i] = limb;
        i += 1;
    }
    (difference, Choice::from(u8::from(borrow)))
}

// For an input below 2q, return its canonical representative.
fn subtract_q(limbs: &[u64; 7]) -> [u64; 7] {
    let (difference, borrow) = sub_limbs(limbs, &Q);
    let mut reduced = [0; 7];
    let mut i = 0;
    while i < 7 {
        reduced[i] = u64::conditional_select(&difference[i], &limbs[i], borrow);
        i += 1;
    }
    reduced
}

// Multiply the limbs of a in START..END, treating a[START] as the low limb.
fn schoolbook_mul<
    const A: usize,
    const B: usize,
    const N: usize,
    const START: usize,
    const END: usize,
>(
    a: &[u64; A],
    b: &[u64; B],
) -> [u64; N] {
    let mut product = [0; N];
    let mut i = 0;
    while i < END - START {
        let a_limb = a[START + i];
        let mut carry = 0;
        let mut j = 0;
        while j < B {
            // A limb product plus two limbs is at most 2^128 - 1.
            let word = u128::from(a_limb) * u128::from(b[j])
                + u128::from(product[i + j])
                + u128::from(carry);
            product[i + j] = word as u64;
            carry = (word >> 64) as u64;
            j += 1;
        }
        product[i + B] = carry;
        i += 1;
    }
    product
}

fn fold_448<const A: usize, const END: usize, const N: usize>(limbs: &[u64; A]) -> [u64; N] {
    // Replace low + 2^448 * high with low + (4c) * high.
    let mut folded = schoolbook_mul::<A, 4, N, 7, END>(limbs, &FOUR_C);
    let mut carry = 0;
    let mut i = 0;
    while i < 7 {
        folded[i] = adc(folded[i], limbs[i], &mut carry);
        i += 1;
    }
    while i < N {
        folded[i] = adc(folded[i], 0, &mut carry);
        i += 1;
    }
    folded
}

// The input is below 2^912 (only 16 bits of limb 14 can be set).
fn reduce_wide(limbs: &[u64; 15]) -> Scalar {
    // Since 4c < 2^226, the first fold is below 2^448 + 2^690 < 2^691.
    let mut first = fold_448::<15, 15, 12>(limbs);
    // The first 11 limbs contain the result. The next fold is below 2^470.
    let mut second = fold_448::<12, 11, 8>(&first);
    // Split at bit 446 and replace the high part (below 2^24) with high * c.
    let high = (second[6] >> 62) | (second[7] << 2);
    let mut folded = [
        second[0],
        second[1],
        second[2],
        second[3],
        second[4],
        second[5],
        second[6] & MASK_62,
    ];
    let mut carry = 0;
    let mut i = 0;
    while i < 7 {
        let word = u128::from(folded[i]) + u128::from(high) * u128::from(C[i]) + u128::from(carry);
        carry = (word >> 64) as u64;
        folded[i] = word as u64;
        i += 1;
    }
    // The final fold is below 2^446 + 2^24 * c < 2q.
    let result = Scalar(subtract_q(&folded));
    Zeroize::zeroize(&mut folded);
    Zeroize::zeroize(&mut second);
    Zeroize::zeroize(&mut first);
    result
}

impl fmt::Debug for Scalar {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("Scalar(..)")
    }
}

impl Default for Scalar {
    fn default() -> Self {
        Self::ZERO
    }
}

impl ConstantTimeEq for Scalar {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl ConditionallySelectable for Scalar {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut limbs = [0; 7];
        let mut i = 0;
        while i < 7 {
            limbs[i] = u64::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(limbs)
    }
}

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for Scalar {}

macro_rules! impl_binop {
    ($trait:ident, $op:ident, $assign_trait:ident, $assign:ident) => {
        impl $trait<&Scalar> for &Scalar {
            type Output = Scalar;

            fn $op(self, rhs: &Scalar) -> Scalar {
                Scalar::$op(self, rhs)
            }
        }

        impl $trait for Scalar {
            type Output = Scalar;

            fn $op(self, rhs: Scalar) -> Scalar {
                Scalar::$op(&self, &rhs)
            }
        }

        impl $trait<&Scalar> for Scalar {
            type Output = Scalar;

            fn $op(self, rhs: &Scalar) -> Scalar {
                Scalar::$op(&self, rhs)
            }
        }

        impl $trait<Scalar> for &Scalar {
            type Output = Scalar;

            fn $op(self, rhs: Scalar) -> Scalar {
                Scalar::$op(self, &rhs)
            }
        }

        impl $assign_trait for Scalar {
            fn $assign(&mut self, rhs: Scalar) {
                *self = Scalar::$op(self, &rhs);
            }
        }

        impl $assign_trait<&Scalar> for Scalar {
            fn $assign(&mut self, rhs: &Scalar) {
                *self = Scalar::$op(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign);
impl_binop!(Sub, sub, SubAssign, sub_assign);
impl_binop!(Mul, mul, MulAssign, mul_assign);

impl Neg for Scalar {
    type Output = Scalar;

    fn neg(self) -> Scalar {
        Scalar::neg(&self)
    }
}

impl Neg for &Scalar {
    type Output = Scalar;

    fn neg(self) -> Scalar {
        Scalar::neg(self)
    }
}

impl core::iter::Sum for Scalar {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, item| acc + item)
    }
}

impl<'a> core::iter::Sum<&'a Self> for Scalar {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::ZERO, |acc, item| acc + item)
    }
}
