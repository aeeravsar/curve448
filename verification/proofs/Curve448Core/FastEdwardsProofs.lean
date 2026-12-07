import Curve448Core.FieldProofs
import Curve448Core.ScalarProofs
import Curve448Math.Edwards

/-! Integer recodings and bucket weights for the fast Edwards448 multipliers. -/

open Aeneas Aeneas.Std Result ControlFlow curve448
open Curve448Math (q)
open scoped BigOperators

namespace Curve448Core.FastEdwardsProofs

set_option maxRecDepth 6000
set_option maxHeartbeats 800000
set_option exponentiation.threshold 512

/-- The order-chain accumulator starts at one copy of the input point. -/
def evalOrderChain : Int :=
  edwards.ORDER_CHAIN.val.foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val)
    1

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
theorem evalOrderChain_eq : evalOrderChain = (q : Int) := by
  unfold evalOrderChain
  rw [edwards.ORDER_CHAIN.eq_def]
  decide +kernel

/-- The unsigned integer in a radix-`base` window. -/
def unsignedDigit (n base w : Nat) : Nat := n / base ^ w % base

theorem unsignedDigit_sum (n base W : Nat) (_hb : 0 < base) :
    ∑ w ∈ Finset.range W, (unsignedDigit n base w : Int) * (base : Int) ^ w =
      (n % base ^ W : Nat) := by
  induction W with
  | zero => simp
  | succ W ih =>
    rw [Finset.sum_range_succ, ih]
    have h := Nat.mod_add_div (n % base ^ (W+1)) (base ^ W)
    rw [pow_succ, Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
    exact_mod_cast (show n % base ^ W + unsignedDigit n base W * base ^ W =
        n % base ^ (W+1) from by
      rw [Nat.mul_comm (unsignedDigit n base W), unsignedDigit]
      simpa only [pow_succ] using h)

/-- The signed digit uses the preceding window's sign as its carry-in. -/
def signedDigit (u carry : Nat → Nat) (base w : Nat) : Int :=
  (u w : Int) + (carry w : Int) - (base : Int) * (carry (w+1) : Int)

theorem signedDigit_sum (n base W : Nat) (hb : 0 < base) (carry : Nat → Nat)
    (hstart : carry 0 = 0) (hstop : carry W = 0) (hn : n < base ^ W) :
    ∑ w ∈ Finset.range W,
        signedDigit (unsignedDigit n base) carry base w * (base : Int) ^ w = (n : Int) := by
  have prefixSum (k : Nat) :
      ∑ w ∈ Finset.range k, signedDigit (unsignedDigit n base) carry base w * (base : Int) ^ w =
        (∑ w ∈ Finset.range k, (unsignedDigit n base w : Int) * (base : Int)^w) -
          (carry k : Int) * (base : Int)^k := by
    induction k with
    | zero => simp [hstart]
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, signedDigit, pow_succ]
      ring
  rw [prefixSum, unsignedDigit_sum n base W hb, hstop, Nat.mod_eq_of_lt hn]
  simp

/-- The two supported window widths leave the highest sign bit above bit 445. -/
theorem last_window_sign_zero (n c W : Nat) (hn : n < 2^446)
    (hparams : (c = 4 ∧ W = 112) ∨ (c = 6 ∧ W = 75)) :
    unsignedDigit n (2^c) (W-1) / 2^(c-1) = 0 := by
  have highest : 446 ≤ c * (W-1) + (c-1) := by
    rcases hparams with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hpow : n < (2^c)^(W-1) * 2^(c-1) := by
    rw [← pow_mul, ← pow_add]
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) highest)
  apply Nat.div_eq_of_lt
  exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul (by positivity)).mpr
    (by simpa only [Nat.mul_comm] using hpow))

/-- Successive suffix sums give each bucket its one-based weight. -/
theorem triangle_bucket_sum {G : Type*} [AddCommMonoid G] (B : Nat) (bucket : Nat → G) :
    (∑ j ∈ Finset.range B, ∑ k ∈ (Finset.range B).filter (j ≤ ·), bucket k) =
      ∑ k ∈ Finset.range B, (k+1) • bucket k := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k hk
  rw [← Finset.sum_filter]
  have indices : (Finset.range B).filter (· ≤ k) = Finset.range (k+1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
    omega
  rw [indices, Finset.sum_const, Finset.card_range]



/-! ### Bit positions for the fixed-base comb -/

def byteBit (bytes : Array U8 56#usize) (i : Nat) : Bool :=
  bytes.val[i / 8]!.val.testBit (i % 8)

def readDigits (base : Nat) (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => readDigits base digit n + base^n * digit n

private theorem readDigits_bound (base : Nat) (digit : Nat → Nat) (h : ∀ i, digit i < base)
    (n : Nat) : readDigits base digit n < base^n := by
  induction n with
  | zero => simp [readDigits]
  | succ n ih =>
    rw [readDigits, pow_succ]
    have hh := Nat.mul_le_mul_left (base^n) (Nat.succ_le_of_lt (h n))
    rw [Nat.mul_succ] at hh
    omega

private theorem readDigits_bit (width : Nat) (_hw : 0 < width) (digit : Nat → Nat)
    (h : ∀ i, digit i < 2^width) (n i : Nat) (hi : i < width * n) :
    (readDigits (2^width) digit n).testBit i = (digit (i/width)).testBit (i%width) := by
  induction n with
  | zero => simp at hi
  | succ n ih =>
    rw [readDigits, Nat.add_comm, ← pow_mul, Nat.testBit_two_pow_mul_add
      _ (by simpa only [← pow_mul] using readDigits_bound _ digit h n)]
    by_cases hs : i < width*n
    · rw [ite_eq_left hs, ih hs]
    · rw [ite_eq_right hs]
      have lo : n * width ≤ i := by rwa [Nat.mul_comm, ← Nat.not_lt]
      have top : i < (n+1)*width := by rwa [Nat.mul_comm]
      have ed : i / width = n := Nat.div_eq_of_lt_le lo top
      have em := Nat.mod_add_div i width
      rw [ed] at em
      rw [ed]
      rw [Nat.mul_comm width n] at em ⊢
      congr 1
      omega

private theorem read_bit_value (n i : Nat) :
    (n.testBit i).toNat = unsignedDigit n 2 i := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  unfold unsignedDigit
  have h : n / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
  by_cases e : n / 2^i % 2 = 1
  · simp [e]
  · have e0 : n / 2^i % 2 = 0 := by omega
    simp [e0]

theorem byte_bits_value (bytes : Array U8 56#usize) :
    (∑ i ∈ Finset.range 448, (byteBit bytes i).toNat * 2^i) =
      readDigits 256 (fun i => bytes.val[i]!.val) 56 := by
  let n := readDigits 256 (fun i => bytes.val[i]!.val) 56
  have h (i : Nat) : bytes.val[i]!.val < 256 := bytes.val[i]!.bv.isLt
  have total : n < 2^448 := by
    change n < 256^56
    exact readDigits_bound _ _ h 56
  have eq : (∑ i ∈ Finset.range 448, (byteBit bytes i).toNat * 2^i) =
      ∑ i ∈ Finset.range 448, unsignedDigit n 2 i * 2^i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [← read_bit_value]
    have e := readDigits_bit 8 (by decide) (fun i => bytes.val[i]!.val) h 56 i hi
    change n.testBit i = byteBit bytes i at e
    rw [e]
  rw [eq]
  have e := unsignedDigit_sum n 2 448 (by decide)
  rw [Nat.mod_eq_of_lt total] at e
  exact_mod_cast e

theorem block_sum (f : Nat → Nat) (width count : Nat) :
    (∑ i ∈ Finset.range (width*count), f i) =
      ∑ j ∈ Finset.range count, ∑ r ∈ Finset.range width, f (width*j+r) := by
  have split (start len : Nat) :
      (∑ i ∈ Finset.range (start+len), f i) =
        (∑ i ∈ Finset.range start, f i) +
          ∑ r ∈ Finset.range len, f (start+r) := by
    induction len with
    | zero => simp
    | succ n ih =>
      simp only [Nat.add_succ, Finset.sum_range_succ, ih, add_assoc]
  induction count with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ, split, ih, Finset.sum_range_succ]


/-! ### Checked extraction of a scalar window across word boundaries -/

open FieldProofs (index_ok next_index sub_ok)
open Aeneas.Std.Result

private theorem scalar_digits (s : scalar.Scalar) :
    ScalarProofs.toNatRust s = readDigits (2^64) (ScalarProofs.digit s) 7 := rfl

private theorem bit_of_scalar (s : scalar.Scalar) (i : Nat) (h : i < 448) :
    (ScalarProofs.toNatRust s).testBit i =
      (ScalarProofs.digit s (i/64)).testBit (i%64) := by
  rw [scalar_digits]
  exact readDigits_bit 64 (by decide) _ (fun j => s.val[j]!.bv.isLt) 7 i h

private theorem low_mask (x m : U64) (width : Nat) (hm : m.val = 2^width-1) :
    (x &&& m).val = x.val % 2^width := by
  change x.val &&& m.val = _
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]

private theorem window_value (s : scalar.Scalar) (bit width word shift : Nat)
    (wordEq : word = bit/64) (shiftEq : shift = bit%64)
    (bitBound : bit < 448) (widthBound : width ≤ 6)
    (v : Nat)
    (hv : v = (ScalarProofs.digit s word >>> shift) |||
      (if 64 < shift+width ∧ word+1 < 7 then
        (ScalarProofs.digit s (word+1) <<< (64-shift)) % 2^64 else 0)) :
    v % 2^width = ScalarProofs.toNatRust s / 2^bit % 2^width := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases h : i < width
  · simp only [h, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
    rw [hv, Nat.testBit_or, Nat.testBit_shiftRight]
    by_cases ilow : shift+i < 64
    · have eqbit : (i+bit)/64 = word := by omega
      have eqshift : (i+bit)%64 = shift+i := by omega
      have bit_lt : i+bit < 448 := by omega
      rw [bit_of_scalar s _ bit_lt, eqbit, eqshift]
      have zero : (if 64 < shift+width ∧ word+1 < 7 then
          (ScalarProofs.digit s (word+1) <<< (64-shift)) % 2^64 else 0).testBit i = false := by
        by_cases hw : 64 < shift+width ∧ word+1 < 7
        · have hi : ¬ 64-shift ≤ i := by omega
          rw [ite_eq_left hw, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
          simp only [hi, decide_false, Bool.false_and, Bool.and_false]
        · simp [hw]
      rw [zero, Bool.or_false]
    · have zero : (ScalarProofs.digit s word).testBit (shift+i) = false :=
        Nat.testBit_lt_two_pow
          ((s.val[word]!.bv.isLt : ScalarProofs.digit s word < 2^64).trans_le
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [zero, Bool.false_or]
      by_cases hasNext : word+1 < 7
      · have cross : 64 < shift+width := by omega
        have bit_lt : i+bit < 448 := by omega
        have i_lt : i < 64 := by omega
        have ish : 64-shift ≤ i := by omega
        have eqbit : (i+bit)/64 = word+1 := by omega
        have eqshift : (i+bit)%64 = i-(64-shift) := by omega
        rw [bit_of_scalar s _ bit_lt, eqbit, eqshift, ite_eq_left ⟨cross,hasNext⟩]
        rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
        simp only [i_lt, ish, decide_true, Bool.true_and]
      · rw [ite_eq_right (fun h => hasNext h.2)]
        have sn := readDigits_bound (2^64) (ScalarProofs.digit s)
          (fun j => s.val[j]!.bv.isLt) 7
        have bt : 448 ≤ i+bit := by omega
        have small : ScalarProofs.toNatRust s < 2^(i+bit) := by
          rw [scalar_digits]
          exact sn.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) bt)
        rw [Nat.testBit_lt_two_pow small, Nat.zero_testBit]
  · simp [h]

theorem unsigned_window_spec (s : scalar.Scalar) (bit width : Usize)
    (hb : bit.val < 448) (hw : 0 < width.val) (hcap : width.val ≤ 6) :
    ∃ out, edwards.unsigned_window s bit width = Result.ok out ∧
      out.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val := by
  obtain ⟨word, ew, nw⟩ := ScalarProofs.spec_exists (Usize.div_spec bit (y := 64#usize) (by decide))
  obtain ⟨shift, es, ns⟩ := ScalarProofs.spec_exists (Usize.rem_spec bit (y := 64#usize) (by decide))
  change word.val = bit.val / 64 at nw
  change shift.val = bit.val % 64 at ns
  have rwBound : word.val < (7#usize).val := by change word.val < 7; omega
  have rsBound : shift.val < 64 := by omega
  obtain ⟨lo, elo, nlo, _⟩ :=
    ScalarProofs.spec_exists (U64.ShiftRight_spec s[word.val]! shift rsBound)
  let sum := Usize.ofNat (shift.val+width.val) (by change _ ≤ 4294967295; omega)
  have nsum : sum.val = shift.val+width.val := rfl
  have esum : shift + width = Result.ok sum := next_index _ _ _
  let next := Usize.ofNat (word.val+1) (by change _ ≤ 4294967295; omega)
  have nnext : next.val = word.val+1 := rfl
  have enext : word + 1#usize = Result.ok next := next_index _ _ _
  let ex := (if sum > 64#usize then
    (do
      let j ← word + 1#usize
      let t ← lift (Array.to_slice s)
      if j < Slice.len t then
        let x ← Array.index_usize s j
        let k ← 64#usize - shift
        let y ← x <<< k
        Result.ok (lo ||| y)
      else Result.ok lo)
    else Result.ok lo)
  obtain ⟨v, ev, nv⟩ : ∃ v, ex = Result.ok v ∧
      v.val = (ScalarProofs.digit s word.val >>> shift.val) |||
        (if 64 < shift.val+width.val ∧ word.val+1 < 7 then
          (ScalarProofs.digit s (word.val+1) <<< (64-shift.val)) % 2^64 else 0) := by
    by_cases cross : sum > 64#usize
    · by_cases has : next < Slice.len s.to_slice
      · have nh : next.val < (7#usize).val := by
          change next.val < (Slice.len s.to_slice).val at has
          simpa using has
        let k := Usize.ofNatCore (64-shift.val)
          (Nat.lt_of_le_of_lt (Nat.sub_le ..) (64#usize).bv.isLt)
        have ek : 64#usize - shift = Result.ok k := sub_ok _ _ (by change shift.val ≤ 64; omega)
        have nk : k.val = 64-shift.val := rfl
        have kBound : k.val < 64 := by change 64 < sum.val at cross; omega
        obtain ⟨v, ev, nv, _⟩ := ScalarProofs.spec_exists
          (U64.ShiftLeft_spec s[next.val]! k kBound)
        refine ⟨lo ||| v, ?_, ?_⟩
        · simp only [ex, cross, ite_true, enext, bind_ok, lift, has, index_ok s next nh, ek, ev]
        · change lo.val ||| v.val = _
          rw [nlo, nv, nk]
          have hcross : 64 < shift.val+width.val := cross
          have hnext : word.val+1 < 7 := nh
          simp only [ite_eq_left (show 64 < shift.val+width.val ∧ word.val+1 < 7
            from ⟨hcross,hnext⟩), nnext, ScalarProofs.digit, Array.getElem!_Nat_eq, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      · have nh : ¬ word.val+1 < 7 := by
          intro hh
          apply has
          change next.val < (Slice.len s.to_slice).val
          simp [nnext, hh]
        refine ⟨lo, by simp only [ex, cross, ite_true, enext, bind_ok, lift, has, ite_false], ?_⟩
        simp only [ite_eq_right (not_and_of_not_right _ nh), Nat.or_zero, nlo,
          ScalarProofs.digit, Array.getElem!_Nat_eq]
    · have nh : ¬ 64 < shift.val+width.val := cross
      refine ⟨lo, by simp only [ex, cross, ite_false], ?_⟩
      simp only [ite_eq_right (not_and_of_not_left _ nh), Nat.or_zero, nlo,
        ScalarProofs.digit, Array.getElem!_Nat_eq]
  obtain ⟨power, ePower, nPower, _⟩ := ScalarProofs.spec_exists
    (U64.ShiftLeft_spec 1#u64 width (by omega))
  have nPower' : power.val = 2^width.val := by
    have small : 2^width.val < U64.size := by
      exact (Nat.pow_le_pow_right (by decide) hcap).trans_lt (by simp [U64.size, U64.numBits, UScalarTy.U64_numBits_eq])
    simpa only [show (1#u64).val = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
      Nat.mod_eq_of_lt small] using nPower
  have check : 1 ≤ power.val := by rw [nPower']; exact Nat.two_pow_pos _
  let mask := UScalar.ofNatCore (ty := .U64) (power.val-1)
    (Nat.lt_of_le_of_lt (Nat.sub_le ..) power.bv.isLt)
  have emask : power - 1#u64 = Result.ok mask := sub_ok _ _ check
  let selected := v &&& mask
  have ns' : selected.val = ScalarProofs.toNatRust s / 2^bit.val % 2^width.val :=
    (low_mask v mask width.val (by change power.val-1 = _; rw [nPower'])).trans
      (window_value s bit.val width.val word.val shift.val nw ns hb hcap v.val nv)
  have safe : selected.val ≤ UScalar.max .U8 := by
    rw [ns']
    have : 2^width.val ≤ 2^6 := Nat.pow_le_pow_right (by decide) hcap
    have := Nat.mod_lt (ScalarProofs.toNatRust s / 2^bit.val) (Nat.two_pow_pos width.val)
    rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
    omega
  refine ⟨UScalar.cast .U8 selected, ?_, ?_⟩
  · simp only [edwards.unsigned_window, ew, es, bind_ok, index_ok s word rwBound, elo, esum]
    change (do
      let v ← ex
      let power ← 1#u64 <<< width
      let mask ← power - 1#u64
      let v ← lift (v &&& mask)
      Result.ok (UScalar.cast .U8 v)) = _
    simp only [ev, ePower, emask, bind_tc_ok, lift, selected]
  · have castEq := UScalar.cast_inBounds_spec .U8 selected safe
    have castEq' : (UScalar.cast .U8 selected).val = selected.val := by
      simpa only [lift, WP.spec_ok] using castEq
    exact castEq'.trans ns'


/-! ### Width-4, width-5 and width-6 signed binary recoding -/

def digitValue (digits : Array I8 447#usize) : Int :=
  ∑ i ∈ Finset.range 447, digits[i]!.val * (2 : Int)^i

def digitBound (width : Nat) (d : I8) : Prop :=
  d.val = 0 ∨ (d.val.natAbs % 2 = 1 ∧ d.val.natAbs < 2^(width-1))

private def pending (n bit carry : Nat) : Int :=
  ((n / 2^bit : Nat) + carry : Nat)

private theorem pending_step_even (n bit width carry : Nat)
    (hw : 1 ≤ width) (hc : carry ≤ 1)
    (he : (n/2^bit % 2^width + carry) % 2 = 0) :
    pending n bit carry = 2 * pending n (bit+1) carry := by
  have eq : 2^width = 2 * 2^(width-1) := by
    conv_lhs => rw [show width = (width-1)+1 by omega, pow_succ, mul_comm]
  rw [Nat.add_mod, eq, Nat.mod_mul_right_mod, Nat.mod_eq_of_lt (by omega : carry < 2)] at he
  have h := Nat.mod_add_div (n/2^bit) 2
  have hnext : n / 2^(bit+1) = n/2^bit/2 := by rw [pow_succ, Nat.div_div_eq_div_mul]
  unfold pending
  rw [hnext]
  omega

private theorem pending_step_odd (n bit width carry : Nat) (digit : Int) (next : Nat)
    (hd : digit = (n/2^bit % 2^width + carry : Nat) - (2^width : Nat) * (next : Int)) :
    pending n bit carry = digit + 2^width * pending n (bit+width) next := by
  unfold pending
  rw [hd, pow_add, ← Nat.div_div_eq_div_mul]
  have h := Nat.mod_add_div (n/2^bit) (2^width)
  have hc : ((n/2^bit % 2^width : Nat) : Int) + (2^width : Int) * (n/2^bit/2^width : Nat) =
      (n/2^bit : Nat) := by exact_mod_cast h
  push_cast
  linarith

private theorem window_parity (w : U8) : (w &&& 1#u8).val = w.val % 2 := by
  change w.val &&& 1 = _
  exact Nat.and_one_is_mod _

private theorem wnaf_odd_step (window : U8) (width : Usize)
    (hw : 4 ≤ width.val) (hcap : width.val ≤ 6)
    (bound : window.val ≤ 2^width.val) (odd : window.val % 2 = 1) :
    ∃ half : Usize, ∃ carry : U8, ∃ shifted digit : I8,
      width - 1#usize = Result.ok half ∧ window >>> half = Result.ok carry ∧
      (UScalar.hcast .I8 carry) <<< width = Result.ok shifted ∧
      (UScalar.hcast .I8 window) - shifted = Result.ok digit ∧
      carry.val = window.val / 2^(width.val-1) ∧ carry.val ≤ 1 ∧
      digit.val = (window.val : Int) - ((2^width.val : Nat) : Int) * (carry.val : Int) ∧
      digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2^(width.val-1) := by
  let half := Usize.ofNatCore (width.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.bv.isLt)
  have nh : half.val = width.val-1 := rfl
  have eh : width - 1#usize = Result.ok half := sub_ok _ _ (by change 1 ≤ width.val; omega)
  obtain ⟨carry, ec, nc, _⟩ := ScalarProofs.spec_exists
    (U8.ShiftRight_spec window half (by omega))
  rw [Nat.shiftRight_eq_div_pow, nh] at nc
  have wc : width.val = 4 ∨ width.val = 5 ∨ width.val = 6 := by omega
  have strict : window.val < 2^width.val := by
    rcases wc with e | e | e <;> simp only [e, Nat.reducePow] at bound ⊢ <;> omega
  have hc : carry.val ≤ 1 := by
    rcases wc with e | e | e <;> simp only [e, Nat.reduceSub, Nat.reducePow] at strict nc <;> omega
  have castW : (UScalar.hcast .I8 window).val = (window.val : Int) := by
    have h : window.val ≤ IScalar.max .I8 := by
      have : 2^width.val ≤ 64 := Nat.pow_le_pow_right (by decide) hcap
      rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]
      omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 window h
  have castC : (UScalar.hcast .I8 carry).val = (carry.val : Int) := by
    have h : carry.val ≤ IScalar.max .I8 := by rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 carry h
  obtain ⟨shifted, es, ns, _⟩ := ScalarProofs.spec_exists
    (I8.ShiftLeft_spec (UScalar.hcast .I8 carry) width (by omega))
  have ns' : shifted.val = ((2^width.val : Nat) : Int) * (carry.val : Int) := by
    rw [ns, castC, Int.shiftLeft_eq]
    have small : carry.val = 0 ∨ carry.val = 1 := by omega
    rcases small with cv|cv <;> rcases wc with e|e|e <;>
      simp only [cv, e, show I8.size = 256 by simp [I8.size,I8.numBits]] <;> decide
  have lo : IScalar.min .I8 ≤ (UScalar.hcast .I8 window).val - shifted.val := by
    rw [castW, ns']
    rw [IScalar.min_IScalarTy_I8_eq, I8.min_eq]
    rcases wc with e | e | e <;> simp only [e, Nat.reducePow, Nat.cast_ofNat] <;> omega
  have hi : (UScalar.hcast .I8 window).val - shifted.val ≤ IScalar.max .I8 := by
    rw [castW, ns']
    rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]
    rcases wc with e | e | e <;> simp only [e, Nat.reducePow, Nat.cast_ofNat] at strict ⊢ <;> omega
  obtain ⟨d, ed, nd⟩ := ScalarProofs.spec_exists (IScalar.sub_spec lo hi)
  rw [castW, ns'] at nd
  refine ⟨half, carry, shifted, d, eh, ec, es, ed, nc, hc, nd, ?_, ?_⟩
  all_goals
    rcases wc with e | e | e <;>
      simp only [e, Nat.reduceSub, Nat.reducePow, Nat.cast_ofNat] at strict nc nd ⊢ <;> omega

private theorem digits_write (digits : Array I8 447#usize) (bit : Usize) (d : I8)
    (hb : bit.val < 447) (hz : digits[bit.val]!.val = 0) :
    digitValue (digits.set bit d) = digitValue digits + d.val * (2 : Int)^bit.val := by
  unfold digitValue
  have member : bit.val ∈ Finset.range 447 := Finset.mem_range.mpr hb
  have weight :
      (∑ i ∈ Finset.range 447, if bit.val = i then d.val * (2 : Int)^i else 0) =
        d.val * (2 : Int)^bit.val := by simp only [Finset.sum_ite_eq, member, ite_true]
  rw [← weight, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases eq : bit.val = i
  · subst i
    rw [FieldProofs.read_set _ _ _ _ rfl hb, hz, ite_eq_left rfl, zero_mul, zero_add]
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq, ite_eq_right eq, add_zero]

private theorem wnaf_loop_spec (s : scalar.Scalar) (hs : ScalarProofs.toNatRust s < 2^446)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 6)
    (digits : Array I8 447#usize) (len : Usize) (carry : U8) (bit : Usize)
    (hbits : len.val ≤ bit.val ∧ len.val ≤ 447)
    (hc : carry.val ≤ 1) (hStop : 447 ≤ bit.val → carry.val = 0)
    (hzero : ∀ i, len.val ≤ i → i < 447 → digits[i]!.val = 0)
    (hvalid : ∀ i < 447, digitBound width.val digits[i]!)
    (leading : carry.val = 0 → 0 < len.val → 0 < digits[len.val-1]!.val)
    (value : digitValue digits + 2^bit.val * pending (ScalarProofs.toNatRust s) bit.val carry.val =
      ScalarProofs.toNatRust s) :
    ∃ out outLen, edwards.wnaf_loop s width digits len carry bit = Result.ok (out,outLen) ∧
      outLen.val ≤ 447 ∧ digitValue out = ScalarProofs.toNatRust s ∧
      (∀ i < 447, digitBound width.val out[i]!) ∧
      (∀ i, outLen.val ≤ i → i < 447 → out[i]!.val = 0) ∧
      (0 < outLen.val → 0 < out[outLen.val-1]!.val) := by
  have wnafSize : edwards.WNAF_BITS = Result.ok 447#usize := by
    rw [edwards.WNAF_BITS.eq_def, edwards.SCALAR_BITS.eq_def]
    exact next_index 446#usize 1#usize (by decide)
  let n := ScalarProofs.toNatRust s
  change digitValue digits + 2^bit.val * pending n bit.val carry.val = n at value
  by_cases h : bit.val < 447
  · obtain ⟨u, eu, nu⟩ := unsigned_window_spec s bit width (by omega) (by omega) hcap
    have uBound : u.val < 2^width.val := by rw [nu]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have modBound : 2^width.val ≤ 64 := Nat.pow_le_pow_right (by decide) hcap
    let window := UScalar.ofNatCore (ty := .U8) (u.val+carry.val) (by change _ < 256; omega)
    have nwin : window.val = u.val+carry.val := rfl
    have ewin : u + carry = Result.ok window := FieldProofs.add_ok _ _ _
    let b := Usize.ofNat (bit.val+1) (by change _ ≤ 4294967295; omega)
    have nb : b.val = bit.val+1 := rfl
    have eb : bit + 1#usize = Result.ok b := next_index _ _ _
    by_cases even : (window &&& 1#u8) = 0#u8
    · have even' : window.val % 2 = 0 := by rw [← window_parity, even]; rfl
      have next : pending n bit.val carry.val = 2 * pending n b.val carry.val := by
        rw [nb]
        apply pending_step_even _ _ width.val carry.val (by omega) hc
        rw [← nu, ← nwin, even']
      have stop : 447 ≤ b.val → carry.val = 0 := by
        intro hh
        have last : bit.val = 446 := by omega
        have top : u.val = 0 := by rw [nu, last, Nat.div_eq_of_lt hs, Nat.zero_mod]
        rw [nwin, top, Nat.zero_add, Nat.mod_eq_of_lt (by omega : carry.val < 2)] at even'
        exact even'
      have state : digitValue digits + 2^b.val * pending n b.val carry.val = n := by
        rw [nb, pow_succ]
        rw [next] at value
        simpa only [nb, mul_assoc] using value
      obtain ⟨o,l,e,hl,ev,hv,hz,hl'⟩ := wnaf_loop_spec s hs width hw hcap digits len carry b
        ⟨by omega, hbits.2⟩ hc stop hzero hvalid leading state
      refine ⟨o,l,?_,hl,ev,hv,hz,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (digits,len,carry,b)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 447#usize from h, ite_true,
        eu, ewin, lift, even, eb]
    · have odd : window.val % 2 = 1 := by
        have hh : (window &&& 1#u8).val ≠ 0 := fun e => even (UScalar.eq_of_val_eq e)
        rw [window_parity] at hh
        omega
      obtain ⟨half, carry', shifted, d, eh, ec, es, ed, nc, cBound, nd, dOdd, dBound⟩ :=
        wnaf_odd_step window width hw hcap (by omega) odd
      let j := Usize.ofNat (bit.val+width.val) (by change _ ≤ 4294967295; omega)
      have nj : j.val = bit.val+width.val := rfl
      have ej : bit + width = Result.ok j := next_index _ _ _
      let out := digits.set bit d
      have hv : digitValue out = digitValue digits + d.val*2^bit.val :=
        digits_write digits bit d h (hzero _ hbits.1 h)
      have stop : 447 ≤ j.val → carry'.val = 0 := by
        intro hj
        have top : 446 ≤ bit.val+(width.val-1) := by omega
        have small : n < 2^(bit.val+(width.val-1)) :=
          hs.trans_le (Nat.pow_le_pow_right (by decide) top)
        rw [pow_add, Nat.mul_comm] at small
        have uSmall : u.val < 2^(width.val-1) := by
          rw [nu]
          exact (Nat.mod_le ..).trans_lt ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr small)
        have eq : window.val < 2^(width.val-1) := by
          have wc : width.val = 4 ∨ width.val = 5 ∨ width.val = 6 := by omega
          rcases wc with e | e | e <;> simp only [e, Nat.reduceSub, Nat.reducePow] at uSmall ⊢ <;> omega
        exact nc.trans (Nat.div_eq_of_lt eq)
      have state : digitValue out + 2^j.val * pending n j.val carry'.val = n := by
        have step := pending_step_odd n bit.val width.val carry.val d.val carry'.val
          (by rw [nd, nwin, nu])
        rw [hv, nj, pow_add]
        rw [step] at value
        simpa only [mul_add, mul_assoc, add_assoc, mul_comm (2^bit.val : Int) d.val] using value
      have ze (i : Nat) (hi : b.val ≤ i) (hh : i < 447) : out[i]!.val = 0 := by
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        exact hzero i (by omega) hh
      have val' (i : Nat) (hi : i < 447) : digitBound width.val out[i]! := by
        by_cases same : bit.val = i
        · rw [FieldProofs.read_set digits bit d i same hi]
          exact Or.inr ⟨dOdd,dBound⟩
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ same]
          exact hvalid i hi
      have lead' (zero : carry'.val = 0) (_ : 0 < b.val) : 0 < out[b.val-1]!.val := by
        have inRange : b.val-1 < (447#usize).val := by change b.val-1 < 447; omega
        rw [FieldProofs.read_set digits bit d (b.val-1) (by omega) inRange,
          nd, zero, Nat.cast_zero, mul_zero, sub_zero]
        omega
      obtain ⟨o,l,e,hl,ev,v,z,hl'⟩ := wnaf_loop_spec s hs width hw hcap out b carry' j
        ⟨by omega, by omega⟩ cBound stop ze val' lead' state
      refine ⟨o,l,?_,hl,ev,v,z,hl'⟩
      unfold edwards.wnaf_loop at e ⊢
      apply FieldProofs.loop_next (y := (out,b,carry',j)) _ e
      simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show bit < 447#usize from h, ite_true,
        eu, ewin, lift, even, ite_false, eh, ec, es, ed, FieldProofs.update_ok digits bit d h, eb, ej, out]
  · have stop := hStop (by omega)
    have zeroTail : n / 2^bit.val = 0 :=
      Nat.div_eq_of_lt (hs.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
    have equal : digitValue digits = n := by simpa only [pending, stop, zeroTail, Nat.zero_add,
      Nat.cast_zero, mul_zero, add_zero] using value
    refine ⟨digits,len,?_,hbits.2,equal,hvalid,hzero,leading stop⟩
    unfold edwards.wnaf_loop
    apply FieldProofs.loop_last
    simp only [edwards.wnaf_loop.body, wnafSize, bind_ok, show ¬ bit < 447#usize from h, ite_false]
termination_by 447-bit.val
decreasing_by
  · change 447-(bit.val+1) < 447-bit.val
    omega
  · change 447-(bit.val+width.val) < 447-bit.val
    omega

theorem wnaf_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s)
    (width : Usize) (hw : 4 ≤ width.val) (hcap : width.val ≤ 6) :
    ∃ digits len, edwards.wnaf s width = Result.ok (digits,len) ∧
      len.val ≤ 447 ∧ digitValue digits = ScalarProofs.toNatRust s ∧
      (∀ i < 447, digitBound width.val digits[i]!) ∧
      (∀ i, len.val ≤ i → i < 447 → digits[i]!.val = 0) ∧
      (0 < len.val → 0 < digits[len.val-1]!.val) := by
  let digits := Array.repeat 447#usize 0#i8
  have hz (i : Nat) (hi : i < 447) : digits[i]!.val = 0 := by
    rw [FieldProofs.read_repeat _ _ hi]
    rfl
  have all_zero : digitValue digits = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [hz i (Finset.mem_range.mp hi), zero_mul]
  have bound := Nat.lt_trans hs (by decide : q < 2^446)
  simpa only [edwards.wnaf, digits] using
    wnaf_loop_spec s bound width hw hcap digits 0#usize 0#u8 0#usize (by decide)
      (by decide) (fun _ => rfl) (fun i _ hi => hz i hi) (fun i hi => Or.inl (hz i hi))
      (fun _ h => (Nat.not_lt_zero _ h).elim)
      (by rw [all_zero]; simp [pending])


/-! ### Zero-carry signed Pippenger windows -/

def windowCarry (n bit : Nat) : Nat :=
  if bit = 0 then 0 else n / 2^(bit-1) % 2

def pippengerDigit (n width bit : Nat) : Int :=
  let u := n / 2^bit % 2^width
  (u : Int) + (windowCarry n bit : Int) -
    (2 : Int)^width * (u / 2^(width-1) : Nat)

private theorem carry_after (n c w : Nat) (hc : 0 < c) :
    windowCarry n (c*(w+1)) = unsignedDigit n (2^c) w / 2^(c-1) := by
  have hpow : 2^c = 2^(c-1)*2 := by
    conv_lhs => rw [show c = c-1+1 by omega, pow_succ]
  have hpos : c*(w+1) ≠ 0 := Nat.mul_ne_zero (Nat.ne_of_gt hc) (by omega)
  unfold windowCarry unsignedDigit
  rw [ite_eq_right hpos, ← pow_mul, hpow, Nat.mod_mul_right_div_self,
    Nat.div_div_eq_div_mul, ← pow_add, Nat.mul_succ,
    show c*w+c-1 = c*w+(c-1) by omega]

theorem pippengerDigit_sum (n c W : Nat) (hn : n < 2^446)
    (params : (c = 4 ∧ W = 112) ∨ (c = 6 ∧ W = 75)) :
    (∑ w ∈ Finset.range W, pippengerDigit n c (c*w) * (2 : Int)^(c*w)) = (n : Int) := by
  have hc : 0 < c := by rcases params with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> decide
  have hW : 0 < W := by rcases params with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> decide
  have enough : 446 ≤ c*W := by rcases params with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  have small : n < (2^c)^W := by
    rw [← pow_mul]
    exact hn.trans_le (Nat.pow_le_pow_right (by decide) enough)
  have hstop : windowCarry n (c*W) = 0 := by
    conv_lhs => rw [← Nat.sub_add_cancel hW, carry_after _ _ _ hc]
    exact last_window_sign_zero n c W hn params
  let carry := fun w => windowCarry n (c*w)
  have sum := signedDigit_sum n (2^c) W (Nat.two_pow_pos c) carry
    (by simp [carry, windowCarry]) hstop small
  rw [← sum]
  apply Finset.sum_congr rfl
  intro w hw
  simp only [pippengerDigit, signedDigit, carry, carry_after _ _ _ hc, unsignedDigit,
    ← pow_mul, Nat.cast_pow, Nat.cast_ofNat]

private theorem window_carry_spec (s : scalar.Scalar) (bit : Usize) (hb : bit.val < 448) :
    ∃ prev, (if bit = 0#usize then ok 0#u8 else
      (do let k ← bit - 1#usize
          edwards.unsigned_window s k 1#usize)) = ok prev ∧
      prev.val = windowCarry (ScalarProofs.toNatRust s) bit.val ∧ prev.val ≤ 1 := by
  by_cases h : bit = 0#usize
  · subst bit
    exact ⟨0#u8, by rw [ite_eq_left rfl], rfl, by decide⟩
  · have hn : bit.val ≠ 0 := fun e => h (UScalar.eq_of_val_eq e)
    let k := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nk : k.val = bit.val-1 := rfl
    have ek : bit - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    obtain ⟨prev, ep, np⟩ := unsigned_window_spec s k 1#usize (by omega) (by decide) (by decide)
    refine ⟨prev, by simp only [h, ite_false, ek, bind_ok, ep], ?_, ?_⟩
    · rw [np, windowCarry, ite_eq_right hn, nk]
      rfl
    · change prev.val = ScalarProofs.toNatRust s / 2^k.val % 2 at np
      rw [np]
      have := Nat.mod_lt (ScalarProofs.toNatRust s / 2^k.val) (by decide : 0 < 2)
      omega

/-- The checked arithmetic before a Pippenger bucket update. -/
theorem pippenger_digit_mir (s : scalar.Scalar) (bit width : Usize)
    (hb : bit.val < 448) (cw : width.val = 4 ∨ width.val = 6) :
    ∃ (unsigned previous : U8) (half : Usize) (sign sum : U8) (shifted digit : I8),
      edwards.unsigned_window s bit width = ok unsigned ∧
      (if bit = 0#usize then ok 0#u8 else (do
        let k ← bit - 1#usize
        edwards.unsigned_window s k 1#usize)) = ok previous ∧
      width - 1#usize = ok half ∧ unsigned >>> half = ok sign ∧
      unsigned + previous = ok sum ∧ (UScalar.hcast .I8 sign) <<< width = ok shifted ∧
      UScalar.hcast .I8 sum - shifted = ok digit ∧
      digit.val = pippengerDigit (ScalarProofs.toNatRust s) width.val bit.val ∧
      digit.val.natAbs ≤ 2^(width.val-1) := by
  obtain ⟨u, eu, nu⟩ := unsigned_window_spec s bit width hb (by omega) (by omega)
  obtain ⟨p, ep, np, vp⟩ := window_carry_spec s bit hb
  have uv : u.val < 2^width.val := by rw [nu]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  let half := Usize.ofNatCore (width.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) width.bv.isLt)
  have nh : half.val = width.val-1 := rfl
  have eh : width - 1#usize = ok half := sub_ok _ _ (by change 1 ≤ width.val; omega)
  obtain ⟨sign, es, ns, _⟩ := ScalarProofs.spec_exists (U8.ShiftRight_spec u half (by omega))
  rw [Nat.shiftRight_eq_div_pow, nh] at ns
  have sn : sign.val ≤ 1 := by
    rcases cw with c|c <;> simp only [c, Nat.reducePow, Nat.reduceSub] at uv ns <;> omega
  have ub : 2^width.val ≤ 64 := Nat.pow_le_pow_right (by decide : (0 : Nat) < 2) (by omega : width.val ≤ 6)
  let sum := UScalar.ofNatCore (ty := .U8) (u.val+p.val) (by change _ < 256; omega)
  have nsum : sum.val = u.val+p.val := rfl
  have esum : u + p = ok sum := FieldProofs.add_ok u p sum.bv.isLt
  have castSum : (UScalar.hcast .I8 sum).val = (sum.val : Int) := by
    have h : (sum.val : Int) ≤ IScalar.max .I8 := by rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 sum h
  have castSign : (UScalar.hcast .I8 sign).val = (sign.val : Int) := by
    have h : (sign.val : Int) ≤ IScalar.max .I8 := by rw [IScalar.max_IScalarTy_I8_eq, I8.max_eq]; omega
    simpa only [WP.spec_ok, lift] using UScalar.hcast_inBounds_spec .I8 sign h
  obtain ⟨shifted, eShifted, nShifted, _⟩ :=
    ScalarProofs.spec_exists (I8.ShiftLeft_spec (UScalar.hcast .I8 sign) width (by omega))
  have shiftedVal : shifted.val = (2 : Int)^width.val * sign.val := by
    rw [nShifted, castSign, Int.shiftLeft_eq]
    have small : sign.val = 0 ∨ sign.val = 1 := by omega
    rcases small with cv|cv <;> rcases cw with c|c <;> simp only [cv,c, show I8.size = 256 by simp [I8.size,I8.numBits]] <;> decide
  have lo : IScalar.min .I8 ≤ (UScalar.hcast .I8 sum).val - shifted.val := by
    rw [castSum, shiftedVal, IScalar.min_IScalarTy_I8_eq, I8.min_eq]
    rcases cw with c|c <;> simp only [c, Int.reducePow] <;> omega
  have hi : (UScalar.hcast .I8 sum).val - shifted.val ≤ IScalar.max .I8 := by
    rw [castSum, shiftedVal, IScalar.max_IScalarTy_I8_eq, I8.max_eq]
    rcases cw with c|c <;> simp only [c, Int.reducePow] <;> omega
  obtain ⟨d, ed, nd⟩ := ScalarProofs.spec_exists (IScalar.sub_spec lo hi)
  rw [castSum, nsum, shiftedVal] at nd
  have bound : d.val.natAbs ≤ 2^(width.val-1) := by
    rcases cw with c|c <;>
      simp only [c, Nat.reduceSub, Nat.reducePow, Int.reducePow] at nd ns uv ⊢ <;> omega
  refine ⟨u,p,half,sign,sum,shifted,d,eu,ep,eh,es,esum,eShifted,ed,?_,bound⟩
  rw [nd, ns, nu, np, pippengerDigit]
  push_cast
  rfl

/-! ### On-curve points modulo projective equality -/

open Curve448Math.Edwards

private abbrev CurvePoint := { P : Coords // OnCurve P }

private def pointSetoid : Setoid CurvePoint where
  r P Q := ProjEq P.val Q.val
  iseqv := ⟨fun _ => projEq_refl _, fun h => projEq_symm h,
    fun {_ Q _} h₁ h₂ => projEq_trans Q.property h₁ h₂⟩

/-- The Edwards448 group before restricting to the prime-order subgroup. -/
def EdwardsGroup := Quotient pointSetoid

def pointClass (P : Coords) (hp : OnCurve P) : EdwardsGroup :=
  Quotient.mk pointSetoid ⟨P, hp⟩

theorem pointClass_eq {P Q : Coords} {hp : OnCurve P} {hq : OnCurve Q} :
    pointClass P hp = pointClass Q hq ↔ ProjEq P Q :=
  ⟨fun e => @Quotient.exact _ pointSetoid ⟨P, hp⟩ ⟨Q, hq⟩ e,
    fun h => @Quotient.sound _ pointSetoid ⟨P, hp⟩ ⟨Q, hq⟩ h⟩

theorem pointClass_eq_of_eq {P Q : Coords} (e : P = Q) (hp : OnCurve P) (hq : OnCurve Q) :
    pointClass P hp = pointClass Q hq := by
  subst Q
  rfl

instance : Add EdwardsGroup where
  add := Quotient.lift₂
    (fun P Q => pointClass (add P.val Q.val) (add_complete P.property Q.property))
    (fun P Q P' Q' hp hq => pointClass_eq.mpr
      (add_projEq_compat P.property P'.property Q.property Q'.property hp hq))

instance : Zero EdwardsGroup where
  zero := pointClass identity identity_onCurve

instance : Neg EdwardsGroup where
  neg := Quotient.lift
    (fun P => pointClass (neg P.val) (neg_onCurve P.property))
    (fun _ _ hp => pointClass_eq.mpr (neg_projEq_compat hp))

instance : AddCommGroup EdwardsGroup where
  add_assoc A B C := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q =>
        induction C using Quotient.inductionOn with
        | h R => exact pointClass_eq.mpr (Curve448Math.Edwards.add_assoc P.property Q.property R.property)
  zero_add A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_left P.property)
  add_zero A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (add_identity_right P.property)
  neg_add_cancel A := by
    induction A using Quotient.inductionOn with
    | h P => exact pointClass_eq.mpr (projEq_trans (add_complete P.property (neg_onCurve P.property))
        (Curve448Math.Edwards.add_comm) (add_neg_right P.property))
  add_comm A B := by
    induction A using Quotient.inductionOn with
    | h P =>
      induction B using Quotient.inductionOn with
      | h Q => exact pointClass_eq.mpr (Curve448Math.Edwards.add_comm)
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero := by intros; rfl
  nsmul_succ := by intros; rfl
  zsmul_zero' := by intros; rfl
  zsmul_succ' := by intros; rfl
  zsmul_neg' := by intros; rfl
  sub_eq_add_neg := by intros; rfl

theorem pointClass_identity : pointClass identity identity_onCurve = 0 := rfl

theorem pointClass_add {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    pointClass (add P Q) (add_complete hp hq) = pointClass P hp + pointClass Q hq := rfl

theorem pointClass_neg {P : Coords} (hp : OnCurve P) :
    pointClass (neg P) (neg_onCurve hp) = - pointClass P hp := rfl

theorem pointClass_double {P : Coords} (hp : OnCurve P) :
    pointClass (double P) (double_complete hp) = (2 : Nat) • pointClass P hp := by
  rw [two_nsmul, ← pointClass_add]
  exact pointClass_eq.mpr (double_eq_add_self hp)

theorem pointClass_scalarAction (n : Nat) {P : Coords} (hp : OnCurve P) :
    pointClass (scalarAction n P) (scalarAction_onCurve n hp) = n • pointClass P hp := by
  induction n with
  | zero => simp only [scalarAction, pointClass_identity, zero_nsmul]
  | succ n ih =>
    exact (pointClass_add (scalarAction_onCurve n hp) hp).trans (by rw [ih, succ_nsmul])

end Curve448Core.FastEdwardsProofs
