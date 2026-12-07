//! Edwards448 projective group arithmetic and point encoding (RFC 8032).

use crate::{FieldElement, Scalar};
use core::{
    fmt,
    ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign},
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq, CtOption};
use zeroize::{Zeroize, Zeroizing};

mod basepoint_tables;
use basepoint_tables::{BASEPOINT_COMB, BASEPOINT_ODD};

// Width-5 nonadjacent form of q, from most to least significant after the
// leading 1 at bit 446. Each pair gives the distance to the next digit and
// that digit. The first subtraction is at bit 223.
const ORDER_CHAIN: [(u8, i8); 40] = [
    (223, -1),
    (9, -13),
    (5, 5),
    (7, 9),
    (9, -11),
    (7, -15),
    (6, 5),
    (7, -9),
    (5, -5),
    (5, 9),
    (6, 13),
    (5, 15),
    (5, -5),
    (5, -7),
    (5, -5),
    (5, 9),
    (6, 1),
    (5, -15),
    (5, -9),
    (6, -13),
    (7, 5),
    (6, -7),
    (5, 9),
    (6, -9),
    (5, 3),
    (5, -7),
    (5, -1),
    (5, -11),
    (5, 9),
    (5, 3),
    (5, 15),
    (5, 3),
    (7, 5),
    (5, 5),
    (5, -11),
    (5, 11),
    (5, 11),
    (5, 1),
    (6, 5),
    (8, -13),
];

#[derive(Clone, Copy, Zeroize)]
struct AffinePoint {
    x: FieldElement,
    y: FieldElement,
}

impl AffinePoint {
    const IDENTITY: Self = Self {
        x: FieldElement::ZERO,
        y: FieldElement::ONE,
    };

    fn select(table: &[Self; 16], digit: u8) -> Self {
        let mut point = Self::IDENTITY;
        let mut i = 0;
        while i < 16 {
            let choice = digit.ct_eq(&(i as u8));
            point.x.conditional_assign(&table[i].x, choice);
            point.y.conditional_assign(&table[i].y, choice);
            i += 1;
        }
        point
    }
}

// Borrow an Edwards representative without copying a slice of wrapped points.
pub(crate) trait EdwardsRepresentative {
    fn as_edwards(&self) -> &EdwardsPoint;
}

/// A point on `x² + y² = 1 - 39081x²y²` in projective coordinates.
///
/// The affine coordinates are `(X/Z, Y/Z)`, with `Z` nonzero.
#[derive(Clone, Copy)]
pub struct EdwardsPoint {
    pub(crate) x: FieldElement,
    pub(crate) y: FieldElement,
    pub(crate) z: FieldElement,
}

/// A 57-byte RFC 8032 encoding of an Edwards448 point.
#[derive(Clone, Copy, Debug, Zeroize)]
pub struct CompressedEdwardsY(pub [u8; 57]);

impl EdwardsPoint {
    /// The additive identity `(0, 1)` of Edwards448.
    pub const IDENTITY: Self = Self::from_extended(
        FieldElement::ZERO,
        FieldElement::ONE,
        FieldElement::ONE,
        FieldElement::ZERO,
    );

    /// The RFC 8032 generator of the prime-order subgroup.
    pub const BASEPOINT: Self = Self {
        x: FieldElement([
            0x26_a82b_c70c_c05e,
            0x80_e18b_0093_8e26,
            0xf7_2ab6_6511_433b,
            0xa3_d3a4_6412_ae1a,
            0x0f_1767_ea6d_e324,
            0x36_da9e_1465_7047,
            0xed_221d_15a6_22bf,
            0x4f_1970_c66b_ed0d,
        ]),
        y: FieldElement([
            0x08_795b_f230_fa14,
            0x13_2c4e_d7c8_ad98,
            0x1c_e67c_39c4_fdbd,
            0x05_a0c2_d73a_d3ff,
            0xa3_9840_8778_9c1e,
            0xc7_624b_ea73_736c,
            0x24_8876_2037_56c9,
            0x69_3f46_716e_b6bc,
        ]),
        z: FieldElement::ONE,
    };

    /// Adds two points using the complete formulas in RFC 8032 §5.2.4.
    pub fn add(&self, rhs: &Self) -> Self {
        let a = self.z * rhs.z;
        let b = a.square();
        let c = self.x * rhs.x;
        let d = self.y * rhs.y;
        let e = -(c * d).mul_small(39081);
        let f = b - e;
        let g = b + e;
        let h = (self.x + self.y) * (rhs.x + rhs.y);
        Self {
            x: a * f * (h - c - d),
            y: a * g * (d - c),
            z: f * g,
        }
    }

    /// Subtracts `rhs` from this point.
    pub fn sub(&self, rhs: &Self) -> Self {
        Self::add(self, &-rhs)
    }

    // RFC 8032 complete addition with rhs.z = 1, so A = self.z.
    fn add_affine(&self, rhs: &AffinePoint) -> Self {
        let a = self.z;
        let b = a.square();
        let c = self.x * rhs.x;
        let d = self.y * rhs.y;
        let e = -(c * d).mul_small(39081);
        let f = b - e;
        let g = b + e;
        let h = (self.x + self.y) * (rhs.x + rhs.y);
        Self {
            x: a * f * (h - c - d),
            y: a * g * (d - c),
            z: f * g,
        }
    }

    fn sub_affine(&self, rhs: &AffinePoint) -> Self {
        self.add_affine(&AffinePoint {
            x: -rhs.x,
            y: rhs.y,
        })
    }

    /// Doubles this point using the complete formulas in RFC 8032 §5.2.4.
    pub fn double(&self) -> Self {
        let b = (self.x + self.y).square();
        let c = self.x.square();
        let d = self.y.square();
        let e = c + d;
        let h = self.z.square();
        let j = e - h.mul_small(2);
        Self {
            x: (b - e) * j,
            y: e * (c - d),
            z: e * j,
        }
    }

    /// Returns `(X * Z, Y * Z, Z², X * Y)` in extended Edwards coordinates.
    pub fn to_extended(&self) -> (FieldElement, FieldElement, FieldElement, FieldElement) {
        (
            self.x * self.z,
            self.y * self.z,
            self.z.square(),
            self.x * self.y,
        )
    }

    /// Converts valid extended Edwards coordinates to projective coordinates.
    pub(crate) const fn from_extended(
        x: FieldElement,
        y: FieldElement,
        z: FieldElement,
        _t: FieldElement,
    ) -> Self {
        Self { x, y, z }
    }

    /// Multiplies this point by the canonical integer represented by `scalar`.
    pub fn mul_scalar(&self, multiplier: &Scalar) -> Self {
        let mut table = [Self::IDENTITY; 16];
        let mut i = 1;
        while i < 16 {
            table[i] = Self::add(&table[i - 1], self);
            i += 1;
        }

        let bytes = Zeroizing::new(multiplier.to_bytes());
        let mut result = Self::IDENTITY;
        // Process all 446 scalar bits with two leading zero bits for full windows.
        // Slice traversal keeps the audited pointer-based loop codegen.
        let mut bytes = IntoIterator::into_iter(bytes.as_slice());
        while let Some(&byte) = bytes.next_back() {
            let digits = [byte >> 4, byte & 0x0f];
            let mut window = 0;
            while window < 2 {
                let digit = digits[window];
                let mut i = 0;
                while i < 4 {
                    result = result.double();
                    i += 1;
                }
                let mut multiple = Self::IDENTITY;
                let mut points = IntoIterator::into_iter(table.as_slice()).enumerate();
                // Aeneas uses its existing model for this explicit slice traversal.
                #[allow(clippy::while_let_on_iterator)]
                while let Some((i, point)) = points.next() {
                    multiple.conditional_assign(point, digit.ct_eq(&(i as u8)));
                }
                result = Self::add(&result, &multiple);
                window += 1;
            }
        }
        table.zeroize();
        result
    }

    /// Multiplies the Edwards448 basepoint by `multiplier` in constant time.
    pub fn mul_base(multiplier: &Scalar) -> Self {
        let bytes = Zeroizing::new(multiplier.to_bytes());
        let mut result = Self::IDENTITY;
        let mut row = 28;
        while row != 0 {
            row -= 1;
            if row != 27 {
                result = result.double();
            }
            // Each 7-byte block contains two 28-bit chunks. The second
            // starts three bytes and four bits into the block.
            let low_byte = row / 8;
            let low_shift = row % 8;
            let high_byte = (row + 28) / 8;
            let high_shift = (row + 28) % 8;
            let mut comb = 0;
            while comb < 4 {
                let offset = 14 * comb;
                let digit = ((bytes[offset + low_byte] >> low_shift) & 1)
                    | (((bytes[offset + high_byte] >> high_shift) & 1) << 1)
                    | (((bytes[offset + 7 + low_byte] >> low_shift) & 1) << 2)
                    | (((bytes[offset + 7 + high_byte] >> high_shift) & 1) << 3);
                let mut multiple = AffinePoint::select(&BASEPOINT_COMB[comb], digit);
                result = result.add_affine(&multiple);
                multiple.zeroize();
                comb += 1;
            }
        }
        result
    }

    /// Computes `[a]a_point + [b]BASEPOINT` in variable time.
    ///
    /// Use this only with public scalars and points.
    pub fn vartime_double_scalar_mul_basepoint(a: &Scalar, a_point: &Self, b: &Scalar) -> Self {
        let (a_digits, a_len) = wnaf(a, 5);
        let (b_digits, b_len) = wnaf(b, 6);
        let a_odd = a_point.odd_multiples::<8>();
        let len = a_len.max(b_len);
        let mut acc = Self::IDENTITY;
        let mut bit = len;
        while bit != 0 {
            if bit != len {
                acc = acc.double();
            }
            bit -= 1;
            let a_digit = a_digits[bit];
            if a_digit != 0 {
                acc = acc.add_signed(&a_odd, a_digit);
            }
            let b_digit = b_digits[bit];
            if b_digit > 0 {
                acc = acc.add_affine(&BASEPOINT_ODD[odd_index(b_digit)]);
            } else if b_digit < 0 {
                acc = acc.sub_affine(&BASEPOINT_ODD[odd_index(b_digit)]);
            }
        }
        acc
    }

    /// Computes the sum of `[scalars[i]]points[i]` in variable time.
    ///
    /// Returns `None` for unequal slice lengths and the identity for empty
    /// slices. Use this only with public scalars and points.
    pub fn vartime_multiscalar_mul(scalars: &[Scalar], points: &[Self]) -> Option<Self> {
        vartime_multiscalar_mul(scalars, points)
    }

    fn vartime_mul_scalar(&self, scalar: &Scalar) -> Self {
        let (digits, mut bit) = wnaf(scalar, 5);
        if bit == 0 {
            return Self::IDENTITY;
        }
        let odd = self.odd_multiples::<8>();
        bit -= 1;
        // The most significant wNAF digit of a positive scalar is positive.
        let mut acc = odd[odd_index(digits[bit])];
        while bit != 0 {
            bit -= 1;
            acc = acc.double();
            let digit = digits[bit];
            if digit != 0 {
                acc = acc.add_signed(&odd, digit);
            }
        }
        acc
    }

    // Callers use N = 4 or 8, with [1, 3, ... 2*N-1]P in slot order.
    fn odd_multiples<const N: usize>(&self) -> [Self; N] {
        let step = self.double();
        let mut odd = [*self; N];
        let mut i = 1;
        while i < N {
            odd[i] = Self::add(&odd[i - 1], &step);
            i += 1;
        }
        odd
    }

    fn add_signed(&self, odd: &[Self], digit: i8) -> Self {
        let point = &odd[odd_index(digit)];
        if digit < 0 {
            Self::sub(self, point)
        } else {
            Self::add(self, point)
        }
    }

    /// Multiplies this point by the Edwards448 cofactor, four.
    pub fn mul_by_cofactor(&self) -> Self {
        self.double().double()
    }

    /// Returns whether this point lies in the prime-order `q` subgroup (`[q]P == O`).
    pub fn is_torsion_free(&self) -> Choice {
        let mut odd = self.odd_multiples::<8>();
        let mut acc = *self;
        let mut i = 0;
        while i < ORDER_CHAIN.len() {
            let (mut doublings, digit) = ORDER_CHAIN[i];
            while doublings != 0 {
                acc = acc.double();
                doublings -= 1;
            }
            acc = acc.add_signed(&odd, digit);
            i += 1;
        }
        odd.zeroize();
        acc.ct_eq(&Self::IDENTITY)
    }

    /// Encodes the affine y coordinate and the low bit of the affine x coordinate.
    pub fn compress(&self) -> CompressedEdwardsY {
        let z_inv = self.z.invert();
        let x = self.x * z_inv;
        let y = self.y * z_inv;
        let mut bytes = [0; 57];
        let y_bytes = y.to_bytes();
        let mut i = 0;
        while i < 56 {
            bytes[i] = y_bytes[i];
            i += 1;
        }
        bytes[56] = x.is_negative().unwrap_u8() << 7;
        CompressedEdwardsY(bytes)
    }
}

impl EdwardsRepresentative for EdwardsPoint {
    fn as_edwards(&self) -> &EdwardsPoint {
        self
    }
}

const SCALAR_BITS: usize = 446;
const WNAF_BITS: usize = SCALAR_BITS + 1;

// Extract a public scalar's unsigned window, zero-extending its upper bits.
fn unsigned_window(scalar: &Scalar, bit: usize, width: usize) -> u8 {
    let word = bit / 64;
    let shift = bit % 64;
    let mut value = scalar.0[word] >> shift;
    if shift + width > 64 && word + 1 < scalar.0.len() {
        value |= scalar.0[word + 1] << (64 - shift);
    }
    (value & ((1 << width) - 1)) as u8
}

// Recode the canonical integer without reducing signed digits modulo q.
// A carry can set bit 446. Bits above it are always zero.
fn wnaf(scalar: &Scalar, width: usize) -> ([i8; WNAF_BITS], usize) {
    let mut digits = [0; WNAF_BITS];
    let mut len = 0;
    let mut carry = 0;
    let mut bit = 0;
    while bit < WNAF_BITS {
        let window = unsigned_window(scalar, bit, width) + carry;
        if window & 1 == 0 {
            // An even window already has a zero low digit. The carry into
            // the next bit is unchanged (bit + carry is either 0 or 2).
            bit += 1;
        } else {
            carry = window >> (width - 1);
            digits[bit] = window as i8 - ((carry as i8) << width);
            len = bit + 1;
            bit += width;
        }
    }
    (digits, len)
}

fn odd_index(digit: i8) -> usize {
    let abs = if digit < 0 { -digit } else { digit };
    usize::from((abs as u8) >> 1)
}

pub(crate) fn vartime_multiscalar_mul(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
) -> Option<EdwardsPoint> {
    if scalars.len() != points.len() {
        return None;
    }
    Some(match scalars.len() {
        0 => EdwardsPoint::IDENTITY,
        1 => points[0].as_edwards().vartime_mul_scalar(&scalars[0]),
        2..=16 => straus(scalars, points),
        17..=48 => pippenger_signed::<8>(scalars, points, 4),
        _ => pippenger_signed::<32>(scalars, points, 6),
    })
}

// Keep the MSM workspaces out of the dispatcher's stack frame.
#[inline(never)]
fn straus(scalars: &[Scalar], points: &[impl EdwardsRepresentative]) -> EdwardsPoint {
    let mut odd = [[EdwardsPoint::IDENTITY; 4]; 16];
    let mut digits = [[0; WNAF_BITS]; 16];
    let mut len = 0;
    let mut i = 0;
    while i < points.len() {
        let (point_digits, point_len) = wnaf(&scalars[i], 4);
        if point_len != 0 {
            odd[i] = points[i].as_edwards().odd_multiples::<4>();
            digits[i] = point_digits;
            len = len.max(point_len);
        }
        i += 1;
    }
    let mut acc = EdwardsPoint::IDENTITY;
    let mut bit = len;
    while bit != 0 {
        if bit != len {
            acc = acc.double();
        }
        bit -= 1;
        let mut i = 0;
        while i < points.len() {
            let digit = digits[i][bit];
            if digit != 0 {
                acc = acc.add_signed(&odd[i], digit);
            }
            i += 1;
        }
    }
    acc
}

#[inline(never)]
fn pippenger_signed<const BUCKETS: usize>(
    scalars: &[Scalar],
    points: &[impl EdwardsRepresentative],
    width: usize,
) -> EdwardsPoint {
    // BUCKETS = 2^(width-1), so a bucket represents each possible nonzero
    // digit magnitude. The caller uses width 4 (8 buckets) or 6 (32 buckets).
    let windows = SCALAR_BITS.div_ceil(width);
    let mut acc = EdwardsPoint::IDENTITY;
    let mut window = windows;
    while window != 0 {
        if window != windows {
            let mut i = 0;
            while i < width {
                acc = acc.double();
                i += 1;
            }
        }
        window -= 1;
        let bit = window * width;
        let mut buckets = [EdwardsPoint::IDENTITY; BUCKETS];
        let mut i = 0;
        while i < scalars.len() {
            let scalar = &scalars[i];
            let unsigned = unsigned_window(scalar, bit, width);
            let previous_sign = if bit == 0 {
                0
            } else {
                unsigned_window(scalar, bit - 1, 1)
            };
            // The signed digit is u_w + b_(w-1) - 2^width * b_w, where b_w
            // is the top bit of u_w. The b terms telescope, and the top
            // sign bit is zero because the windows cover more than 446 bits.
            let sign = unsigned >> (width - 1);
            let digit = (unsigned + previous_sign) as i8 - ((sign as i8) << width);
            if digit != 0 {
                let abs = if digit < 0 { -digit } else { digit };
                let bucket = &mut buckets[usize::from(abs as u8) - 1];
                let point = points[i].as_edwards();
                *bucket = if digit < 0 {
                    EdwardsPoint::sub(bucket, point)
                } else {
                    EdwardsPoint::add(bucket, point)
                };
            }
            i += 1;
        }

        // Each bucket of magnitude j contributes to j running sums.
        let mut running = buckets[BUCKETS - 1];
        acc = EdwardsPoint::add(&acc, &running);
        let mut j = BUCKETS - 1;
        while j != 0 {
            j -= 1;
            running = EdwardsPoint::add(&running, &buckets[j]);
            acc = EdwardsPoint::add(&acc, &running);
        }
    }
    acc
}

impl CompressedEdwardsY {
    /// Decodes a canonical RFC 8032 point encoding.
    pub fn decompress(&self) -> CtOption<EdwardsPoint> {
        let mut y_bytes = [0; 56];
        let mut i = 0;
        while i < 56 {
            y_bytes[i] = self.0[i];
            i += 1;
        }
        let last = self.0[56];
        let y = FieldElement::from_bytes_canonical(&y_bytes);
        let canonical_y = y.is_some();
        let y = y.unwrap_or(FieldElement::ZERO);
        let y2 = y.square();
        let u = y2 - FieldElement::ONE;
        let v = -y2.mul_small(39081) - FieldElement::ONE;
        let (was_square, x_pos) = FieldElement::sqrt_ratio_m1(&u, &v);
        let sign = Choice::from(last >> 7);
        let x = FieldElement::conditional_select(&x_pos, &-x_pos, sign);
        let valid = (last & 0x7f).ct_eq(&0) & canonical_y & was_square & !(x_pos.is_zero() & sign);
        CtOption::new(
            EdwardsPoint {
                x,
                y,
                z: FieldElement::ONE,
            },
            valid,
        )
    }
}

impl ConstantTimeEq for CompressedEdwardsY {
    fn ct_eq(&self, other: &Self) -> Choice {
        self.0.ct_eq(&other.0)
    }
}

impl PartialEq for CompressedEdwardsY {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for CompressedEdwardsY {}

impl fmt::Debug for EdwardsPoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("EdwardsPoint(..)")
    }
}

impl Zeroize for EdwardsPoint {
    fn zeroize(&mut self) {
        self.x.zeroize();
        self.y.zeroize();
        self.z.zeroize();
        // Keep the cleared point valid with a nonzero projective Z.
        *self = Self::IDENTITY;
    }
}

impl ConditionallySelectable for EdwardsPoint {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: FieldElement::conditional_select(&a.x, &b.x, choice),
            y: FieldElement::conditional_select(&a.y, &b.y, choice),
            z: FieldElement::conditional_select(&a.z, &b.z, choice),
        }
    }
}

impl ConstantTimeEq for EdwardsPoint {
    fn ct_eq(&self, other: &Self) -> Choice {
        (self.x * other.z).ct_eq(&(other.x * self.z))
            & (self.y * other.z).ct_eq(&(other.y * self.z))
    }
}

impl PartialEq for EdwardsPoint {
    fn eq(&self, other: &Self) -> bool {
        bool::from(self.ct_eq(other))
    }
}

impl Eq for EdwardsPoint {}

impl Neg for &EdwardsPoint {
    type Output = EdwardsPoint;

    fn neg(self) -> Self::Output {
        EdwardsPoint {
            x: -self.x,
            y: self.y,
            z: self.z,
        }
    }
}

impl Neg for EdwardsPoint {
    type Output = Self;

    fn neg(self) -> Self::Output {
        <&Self as Neg>::neg(&self)
    }
}

macro_rules! impl_binop {
    ($trait:ident, $method:ident, $assign_trait:ident, $assign_method:ident, $rhs:ty, $operation:path) => {
        impl $trait<&$rhs> for &EdwardsPoint {
            type Output = EdwardsPoint;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                $operation(self, rhs)
            }
        }

        impl $trait<$rhs> for EdwardsPoint {
            type Output = Self;

            fn $method(self, rhs: $rhs) -> Self::Output {
                <&Self as $trait<&$rhs>>::$method(&self, &rhs)
            }
        }

        impl $trait<&$rhs> for EdwardsPoint {
            type Output = Self;

            fn $method(self, rhs: &$rhs) -> Self::Output {
                <&Self as $trait<&$rhs>>::$method(&self, rhs)
            }
        }

        impl $trait<$rhs> for &EdwardsPoint {
            type Output = EdwardsPoint;

            fn $method(self, rhs: $rhs) -> Self::Output {
                <Self as $trait<&$rhs>>::$method(self, &rhs)
            }
        }

        impl $assign_trait<$rhs> for EdwardsPoint {
            fn $assign_method(&mut self, rhs: $rhs) {
                *self = $operation(self, &rhs);
            }
        }

        impl $assign_trait<&$rhs> for EdwardsPoint {
            fn $assign_method(&mut self, rhs: &$rhs) {
                *self = $operation(self, rhs);
            }
        }
    };
}

impl_binop!(
    Add,
    add,
    AddAssign,
    add_assign,
    EdwardsPoint,
    EdwardsPoint::add
);
impl_binop!(
    Sub,
    sub,
    SubAssign,
    sub_assign,
    EdwardsPoint,
    EdwardsPoint::sub
);
impl_binop!(
    Mul,
    mul,
    MulAssign,
    mul_assign,
    Scalar,
    EdwardsPoint::mul_scalar
);

impl core::hash::Hash for CompressedEdwardsY {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

impl AsRef<[u8]> for CompressedEdwardsY {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl core::iter::Sum for EdwardsPoint {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self::IDENTITY, |acc, item| acc + item)
    }
}

impl<'a> core::iter::Sum<&'a Self> for EdwardsPoint {
    fn sum<I: Iterator<Item = &'a Self>>(iter: I) -> Self {
        iter.fold(Self::IDENTITY, |acc, item| acc + item)
    }
}
