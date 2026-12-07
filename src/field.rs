//! Arithmetic modulo the Goldilocks prime `2^448 - 2^224 - 1`.

use core::{fmt, ops};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::Zeroize;

const MASK56: u64 = (1 << 56) - 1;
const MODULUS: [u64; 8] = [
    MASK56,
    MASK56,
    MASK56,
    MASK56,
    MASK56 - 1,
    MASK56,
    MASK56,
    MASK56,
];

/// A field element stored as eight little-endian radix-2^56 limbs.
///
/// Each limb is below `2^56`. A representative can be as large as `2^448 - 1`.
/// Encoding, equality, and sign use the canonical representative modulo `p`.
#[derive(Clone, Copy, Default, Zeroize)]
pub struct FieldElement(pub(crate) [u64; 8]);

impl FieldElement {
    /// The additive identity `0`.
    pub const ZERO: Self = Self([0; 8]);
    /// The multiplicative identity `1`.
    pub const ONE: Self = Self::from_u64(1);
    /// The field element `-1 mod p`.
    pub const MINUS_ONE: Self = Self([
        MASK56 - 1,
        MASK56,
        MASK56,
        MASK56,
        MASK56 - 1,
        MASK56,
        MASK56,
        MASK56,
    ]);

    /// Constructs a field element from a 64-bit unsigned integer.
    pub const fn from_u64(v: u64) -> Self {
        Self([v & MASK56, v >> 56, 0, 0, 0, 0, 0, 0])
    }

    /// Decodes a little-endian integer modulo `p`, accepting all 56-byte inputs.
    pub fn from_bytes_mod_p(bytes: &[u8; 56]) -> Self {
        let mut limbs = [0; 8];
        let mut i = 0;
        while i < 8 {
            let j = 7 * i;
            limbs[i] = u64::from_le_bytes([
                bytes[j],
                bytes[j + 1],
                bytes[j + 2],
                bytes[j + 3],
                bytes[j + 4],
                bytes[j + 5],
                bytes[j + 6],
                0,
            ]);
            i += 1;
        }
        Self(limbs)
    }

    /// Decodes a canonical little-endian integer in `[0, p)`.
    pub fn from_bytes_canonical(bytes: &[u8; 56]) -> CtOption<Self> {
        let value = Self::from_bytes_mod_p(bytes);
        let (_, borrowed) = value.subtract_modulus();
        CtOption::new(value, borrowed)
    }

    /// Encodes the canonical representative as 56 little-endian bytes.
    pub fn to_bytes(&self) -> [u8; 56] {
        let limbs = self.canonical().0;
        let mut bytes = [0; 56];
        let mut i = 0;
        while i < 8 {
            let word = limbs[i].to_le_bytes();
            let j = 7 * i;
            bytes[j] = word[0];
            bytes[j + 1] = word[1];
            bytes[j + 2] = word[2];
            bytes[j + 3] = word[3];
            bytes[j + 4] = word[4];
            bytes[j + 5] = word[5];
            bytes[j + 6] = word[6];
            i += 1;
        }
        bytes
    }

    fn subtract_modulus(&self) -> (Self, Choice) {
        let mut borrow = 0;
        let mut difference = [0; 8];
        let mut i = 0;
        while i < 8 {
            // Each difference is in [-2^56, 2^56 - 1], so its top bit is the borrow.
            let limb = self.0[i].wrapping_sub(MODULUS[i] + borrow);
            borrow = limb >> 63;
            difference[i] = limb & MASK56;
            i += 1;
        }
        (Self(difference), Choice::from(borrow as u8))
    }

    fn canonical(&self) -> Self {
        let (difference, borrowed) = self.subtract_modulus();
        Self::conditional_select(&difference, self, borrowed)
    }

    /// Returns `self + rhs mod p`.
    pub fn add(&self, rhs: &Self) -> Self {
        let mut sum = [0; 8];
        let mut i = 0;
        while i < 8 {
            sum[i] = u128::from(self.0[i] + rhs.0[i]);
            i += 1;
        }
        Self::carry_reduce(sum)
    }

    /// Returns `self - rhs mod p`.
    pub fn sub(&self, rhs: &Self) -> Self {
        // Add 2p limbwise so that subtracting any weakly reduced limb is safe.
        let mut difference = [0; 8];
        let mut i = 0;
        while i < 8 {
            difference[i] = u128::from(self.0[i] + 2 * MODULUS[i] - rhs.0[i]);
            i += 1;
        }
        Self::carry_reduce(difference)
    }

    /// Returns `-self mod p`.
    pub fn neg(&self) -> Self {
        Self::ZERO.sub(self)
    }

    /// Returns `self * rhs mod p`.
    pub fn mul(&self, rhs: &Self) -> Self {
        let a = &self.0;
        let b = &rhs.0;
        let a_lo = [a[0], a[1], a[2], a[3]];
        let a_hi = [a[4], a[5], a[6], a[7]];
        let b_lo = [b[0], b[1], b[2], b[3]];
        let b_hi = [b[4], b[5], b[6], b[7]];
        let a_sum = [a[0] + a[4], a[1] + a[5], a[2] + a[6], a[3] + a[7]];
        let b_sum = [b[0] + b[4], b[1] + b[5], b[2] + b[6], b[3] + b[7]];
        let low = Self::mul_four(&a_lo, &b_lo);
        let high = Self::mul_four(&a_hi, &b_hi);
        let sum = Self::mul_four(&a_sum, &b_sum);

        Self::karatsuba_reduce(&low, &high, &sum)
    }

    #[inline]
    fn karatsuba_reduce(low: &[u128; 7], high: &[u128; 7], sum: &[u128; 7]) -> Self {
        // For T = 2^224, the product is low + (sum - low - high)T + high*T^2.
        // Replacing T^2 with T + 1 gives (low + high) + (sum - low)T.
        // With B = 2^56, coefficients of low and high are below 4 B^2, and
        // coefficients of sum are below 16 B^2. Each reduced slot is below 40 B^2.
        let mut product = [0; 11];
        let mut i = 0;
        while i < 7 {
            product[i] += low[i] + high[i];
            product[i + 4] += sum[i] - low[i];
            i += 1;
        }
        // Fold coefficients of B^8 through B^10 using B^8 = B^4 + 1 mod p.
        let mut i = 8;
        while i < 11 {
            let coefficient = product[i];
            product[i - 8] += coefficient;
            product[i - 4] += coefficient;
            i += 1;
        }
        Self::carry_reduce([
            product[0], product[1], product[2], product[3], product[4], product[5], product[6],
            product[7],
        ])
    }

    fn mul_four(a: &[u64; 4], b: &[u64; 4]) -> [u128; 7] {
        let mut product = [0; 7];
        let mut i = 0;
        while i < 4 {
            let mut j = 0;
            while j < 4 {
                product[i + j] += u128::from(a[i]) * u128::from(b[j]);
                j += 1;
            }
            i += 1;
        }
        product
    }

    fn square_four(a: &[u64; 4]) -> [u128; 7] {
        let mut product = [0; 7];
        let mut i = 0;
        while i < 4 {
            let limb = u128::from(a[i]);
            product[2 * i] += limb * limb;
            let mut j = i + 1;
            while j < 4 {
                product[i + j] += (limb * u128::from(a[j])) << 1;
                j += 1;
            }
            i += 1;
        }
        product
    }

    // With B = 2^56, every input coefficient is below 64 B^2. The first pass
    // carries out q < 128 B and folds it back as q(B^4 + 1). The second pass
    // carries out at most one. If it carries one, the remaining integer is
    // below 128 B(B^4 + 1), so the third pass cannot carry out again.
    fn carry_reduce(mut limbs: [u128; 8]) -> Self {
        let mut pass = 0;
        while pass < 3 {
            let mut carry = 0;
            let mut i = 0;
            while i < 8 {
                let wide = limbs[i] + carry;
                limbs[i] = wide & u128::from(MASK56);
                carry = wide >> 56;
                i += 1;
            }
            limbs[0] += carry;
            limbs[4] += carry;
            pass += 1;
        }
        Self([
            limbs[0] as u64,
            limbs[1] as u64,
            limbs[2] as u64,
            limbs[3] as u64,
            limbs[4] as u64,
            limbs[5] as u64,
            limbs[6] as u64,
            limbs[7] as u64,
        ])
    }

    /// Returns `self^2 mod p`.
    pub fn square(&self) -> Self {
        let a = &self.0;
        let a_lo = [a[0], a[1], a[2], a[3]];
        let a_hi = [a[4], a[5], a[6], a[7]];
        let a_sum = [a[0] + a[4], a[1] + a[5], a[2] + a[6], a[3] + a[7]];
        let low = Self::square_four(&a_lo);
        let high = Self::square_four(&a_hi);
        let sum = Self::square_four(&a_sum);
        Self::karatsuba_reduce(&low, &high, &sum)
    }

    /// Returns `self * k mod p` for a 32-bit unsigned integer `k`.
    pub fn mul_small(&self, k: u32) -> Self {
        let mut product = [0; 8];
        let mut i = 0;
        while i < 8 {
            product[i] = u128::from(self.0[i]) * u128::from(k);
            i += 1;
        }
        Self::carry_reduce(product)
    }

    /// Returns whether this field element equals zero modulo `p`.
    pub fn is_zero(&self) -> Choice {
        self.ct_eq(&Self::ZERO)
    }

    /// Returns the least significant bit of the canonical representative.
    pub fn is_negative(&self) -> Choice {
        Choice::from((self.canonical().0[0] & 1) as u8)
    }

    /// Returns the unique non-negative representative in `{self, -self}`.
    pub fn ct_abs(&self) -> Self {
        Self::conditional_select(self, &self.neg(), self.is_negative())
    }

    fn square_n(&self, n: usize) -> Self {
        let mut result = *self;
        let mut i = 0;
        while i < n {
            result = result.square();
            i += 1;
        }
        result
    }

    /// Raises this element to `(p - 3) / 4`.
    pub fn pow_p_minus_3_div_4(&self) -> Self {
        // xN = self^(2^N - 1). Appending M ones is xN^(2^M) * xM.
        let x2 = self.square().mul(self);
        let x3 = x2.square().mul(self);
        let x6 = x3.square_n(3).mul(&x3);
        let x9 = x6.square_n(3).mul(&x3);
        let x18 = x9.square_n(9).mul(&x9);
        let x27 = x18.square_n(9).mul(&x9);
        let x54 = x27.square_n(27).mul(&x27);
        let x108 = x54.square_n(54).mul(&x54);
        let x111 = x108.square_n(3).mul(&x3);
        let x222 = x111.square_n(111).mul(&x111);
        let x223 = x222.square().mul(self);

        // The exponent has 223 ones, one zero, and 222 ones in binary.
        x223.square_n(223).mul(&x222)
    }

    /// Returns the multiplicative inverse, with zero mapped to zero.
    pub fn invert(&self) -> Self {
        self.pow_p_minus_3_div_4().square_n(2).mul(self)
    }

    /// Replaces each element with its multiplicative inverse, preserving zeros.
    ///
    /// Uses one inversion per chunk of at most 64 elements and runs in constant
    /// time with respect to the elements. The slice length is public.
    pub fn batch_invert(mut inputs: &mut [Self]) {
        let mut prefixes = [Self::ONE; 64];
        while !inputs.is_empty() {
            let len = inputs.len().min(prefixes.len());
            let (chunk, rest) = inputs.split_at_mut(len);
            let mut product = Self::ONE;
            let mut i = 0;
            while i < len {
                prefixes[i] = product;
                let element = Self::conditional_select(&chunk[i], &Self::ONE, chunk[i].is_zero());
                product *= element;
                i += 1;
            }

            let mut inverse = product.invert();
            while i > 0 {
                i -= 1;
                let zero = chunk[i].is_zero();
                let element = Self::conditional_select(&chunk[i], &Self::ONE, zero);
                chunk[i] = Self::conditional_select(&(inverse * prefixes[i]), &Self::ZERO, zero);
                inverse *= element;
            }
            inputs = rest;
        }
        prefixes.zeroize();
    }

    /// Returns the square flag and nonnegative root as in RFC 9496 §5.2.
    ///
    /// For nonzero inputs, the root is of `u/v` if the flag is set, and of
    /// `-u/v` otherwise. A zero numerator returns `(1, 0)`. A zero denominator
    /// with a nonzero numerator returns `(0, 0)`.
    pub fn sqrt_ratio_m1(u: &Self, v: &Self) -> (Choice, Self) {
        let r = u.mul(&u.mul(v).pow_p_minus_3_div_4());
        let check = v.mul(&r.square());
        (check.ct_eq(u), r.ct_abs())
    }
}

impl fmt::Debug for FieldElement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Keep formatting independent of the field element's value.
        f.write_str("FieldElement(..)")
    }
}

impl ConstantTimeEq for FieldElement {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.canonical().0.ct_eq(&other.canonical().0)
    }
}

impl ConditionallySelectable for FieldElement {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut limbs = [0; 8];
        let mut i = 0;
        while i < 8 {
            limbs[i] = u64::conditional_select(&a.0[i], &b.0[i], choice);
            i += 1;
        }
        Self(limbs)
    }
}

impl PartialEq for FieldElement {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for FieldElement {}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident) => {
        impl ops::$trait for &FieldElement {
            type Output = FieldElement;

            fn $method(self, rhs: Self) -> FieldElement {
                FieldElement::$method(self, rhs)
            }
        }

        impl ops::$trait for FieldElement {
            type Output = Self;

            fn $method(self, rhs: Self) -> Self {
                Self::$method(&self, &rhs)
            }
        }

        impl ops::$trait<&FieldElement> for FieldElement {
            type Output = Self;

            fn $method(self, rhs: &Self) -> Self {
                Self::$method(&self, rhs)
            }
        }

        impl ops::$trait<FieldElement> for &FieldElement {
            type Output = FieldElement;

            fn $method(self, rhs: FieldElement) -> FieldElement {
                FieldElement::$method(self, &rhs)
            }
        }

        impl ops::$assign_trait for FieldElement {
            fn $assign_method(&mut self, rhs: Self) {
                *self = Self::$method(self, &rhs);
            }
        }

        impl ops::$assign_trait<&FieldElement> for FieldElement {
            fn $assign_method(&mut self, rhs: &Self) {
                *self = Self::$method(self, rhs);
            }
        }
    };
}

impl_binop!(Add, add, AddAssign, add_assign);
impl_binop!(Sub, sub, SubAssign, sub_assign);
impl_binop!(Mul, mul, MulAssign, mul_assign);

impl ops::Neg for FieldElement {
    type Output = Self;

    fn neg(self) -> Self {
        Self::neg(&self)
    }
}

impl ops::Neg for &FieldElement {
    type Output = FieldElement;

    fn neg(self) -> FieldElement {
        FieldElement::neg(self)
    }
}
