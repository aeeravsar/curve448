import Curve448Core.Funs
import Curve448Math

open Aeneas Aeneas.Std Result ControlFlow WP curve448

namespace Curve448Core.ScalarProofs

set_option exponentiation.threshold 1024
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

-- The value of 2^64 is written as a numeral so omega treats it as a coefficient.
local notation "radix" => (18446744073709551616 : Nat)
private abbrev order := Curve448Math.q
private abbrev delta := Curve448Math.c
private abbrev fourDelta := Curve448Math.fourC

-- Read a prefix of a little-endian digit sequence, with the newest digit
-- at the highest position. Offsets below are in words.
def decode (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => decode digit n + radix ^ n * digit n

abbrev digit {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Nat) : Nat :=
  a.val[i]!.val

private abbrev value {N : Std.Usize} (a : Std.Array Std.U64 N) : Nat :=
  decode (digit a) N.val

/-- Decode the seven Rust limbs as a little-endian radix-2^64 integer. -/
def toNatRust (s : scalar.Scalar) : Nat := value s

/-- The Rust representation is canonical when its value is below the subgroup order. -/
def ValidRust (s : scalar.Scalar) : Prop := toNatRust s < Curve448Math.q

/-- Decode all fifteen limbs passed to the Rust wide reducer. -/
def wideToNatRust (x : Std.Array Std.U64 15#usize) : Nat := value x

private theorem limb_lt (x : Std.U64) : x.val < radix := by
  have := U64.le_max x
  omega

private theorem decode_congr {f g : Nat → Nat} {n : Nat}
    (h : ∀ i < n, f i = g i) : decode f n = decode g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [decode, decode, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem decode_add (f g : Nat → Nat) (n : Nat) :
    decode (fun i => f i + g i) n = decode f n + decode g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [decode, ih]; ring

private theorem decode_mul (f : Nat → Nat) (c n : Nat) :
    decode (fun i => c * f i) n = c * decode f n := by
  induction n with
  | zero => simp [decode]
  | succ n ih => simp only [decode, ih]; ring

private theorem decode_zero (n : Nat) : decode (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [decode, ih]

private theorem decode_split (f : Nat → Nat) (lo hi : Nat) :
    decode f (lo + hi) = decode f lo + radix ^ lo * decode (fun j => f (lo + j)) hi := by
  induction hi with
  | zero => simp [decode]
  | succ hi ih =>
    change decode f (lo + hi) + radix ^ (lo + hi) * f (lo + hi) = _
    rw [ih, Nat.pow_add]
    simp only [decode]
    ring

private theorem decode_lt {f : Nat → Nat} {n : Nat} (h : ∀ i < n, f i < radix) :
    decode f n < radix ^ n := by
  induction n with
  | zero => simp [decode]
  | succ n ih =>
    have hlo := ih (fun i hi => h i (by omega))
    have hhi := Nat.mul_le_mul_left (radix ^ n) (Nat.le_of_lt_succ (h n (by omega)))
    rw [decode, Nat.pow_succ]
    change _ < radix ^ n * (18446744073709551615 + 1)
    rw [Nat.mul_add, Nat.mul_one]
    omega

theorem prefix_lt {N : Std.Usize} (a : Std.Array Std.U64 N) (n : Nat) :
    decode (digit a) n < radix ^ n := decode_lt (fun _ _ => limb_lt _)

private theorem read_eq {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (h : i.val < N.val) : a.index_usize i = ok a.val[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hi, getElem!_pos a.val i.val hi]

private theorem update_eq {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) : a.update i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.update, Std.Array.set, List.getElem?_eq_getElem hi]

private theorem digit_set_self {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) : digit (a.set i x) i.val = x.val := by
  have hx := Std.Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, by simpa using h⟩
  simpa only [Std.Array.getElem!_Nat_eq] using congrArg UScalar.val hx

private theorem digit_set_other {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) {j : Nat} (h : i.val ≠ j) : digit (a.set i x) j = digit a j := by
  simpa only [Std.Array.getElem!_Nat_eq] using
    congrArg UScalar.val (Std.Array.getElem!_Nat_set_ne a i j x h)

private theorem digit_repeat {N : Std.Usize} (i : Nat) (h : i < N.val) :
    digit (Std.Array.repeat N 0#u64) i = 0 := by
  have hi : i < (List.replicate N.val 0#u64).length := by simpa using h
  simp [digit, getElem!_pos (List.replicate N.val 0#u64) i hi]

private theorem value_repeat (N : Std.Usize) : value (Std.Array.repeat N 0#u64) = 0 :=
  (decode_congr digit_repeat).trans (decode_zero _)

-- A checked write changes just one weighted term of the full value.
private theorem value_set {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) :
    value (a.set i x) + radix ^ i.val * digit a i.val =
      value a + radix ^ i.val * x.val := by
  change decode (digit (a.set i x)) N.val + _ = decode (digit a) N.val + _
  have hbound := h
  generalize N.val = n at h ⊢
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : i.val = n
    · subst n
      have hp : decode (digit (a.set i x)) i.val = decode (digit a) i.val :=
        decode_congr (fun j hj => digit_set_other a i x (by omega))
      rw [decode, decode, hp, digit_set_self a i x hbound]
      ac_rfl
    · rw [decode, decode, digit_set_other a i x he]
      have := ih (by omega)
      omega

theorem spec_exists {α : Type} {m : Result α} {p : α → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

private theorem carry128 (word : Std.U128) :
    ∃ hi : Std.U128, (word >>> 64#i32) = ok hi ∧ hi.val = word.val / radix := by
  obtain ⟨hi, he, hv, _⟩ :=
    spec_exists (U128.ShiftRight_IScalar_spec word 64#i32 (by decide) (by decide))
  exact ⟨hi, he, by simpa [Nat.shiftRight_eq_div_pow] using hv⟩

private theorem split_word {word hi : Std.U128} {n : Nat}
    (hw : word.val = n) (hh : hi.val = word.val / radix) :
    (UScalar.cast .U64 word).val + radix * (UScalar.cast .U64 hi).val = n := by
  have hhi : hi.val < radix := by
    rw [hh]
    apply Nat.div_lt_of_lt_mul
    have := U128.le_max word
    omega
  rw [UScalar.cast_val_eq, UScalar.cast_val_eq]
  change word.val % radix + radix * (hi.val % radix) = n
  rw [Nat.mod_eq_of_lt hhi, hh, Nat.mod_add_div, hw]

private theorem adc_spec (a b carry : Std.U64) :
    scalar.adc a b carry ⦃ r => r.1.val + radix * r.2.val = a.val + b.val + carry.val ⦄ := by
  have ha := limb_lt a
  have hb := limb_lt b
  have hc := limb_lt carry
  have hab : (core.convert.num.FromU128U64.from a).val +
      (core.convert.num.FromU128U64.from b).val ≤ U128.max := by
    simp only [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨ab, hab', habv⟩ := spec_exists (U128.add_spec hab)
  change ab.val = _ at habv
  simp only [core.convert.num.FromU128U64.from_val_eq] at habv
  have hs : ab.val + (core.convert.num.FromU128U64.from carry).val ≤ U128.max := by
    simp only [habv, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨word, hw, hwv⟩ := spec_exists (U128.add_spec hs)
  change word.val = _ at hwv
  simp only [habv, core.convert.num.FromU128U64.from_val_eq] at hwv
  obtain ⟨hi, hshift, hhi⟩ := carry128 word
  simpa +zetaHave only [scalar.adc, lift, bind_ok, hab', hw, hshift, spec_ok] using split_word hwv hhi

-- The unvisited suffix is unchanged. This also keeps the carry slot of a
-- schoolbook row unchanged until the row's final write.
private def Scan {N : Std.Usize} (initial : Std.Array Std.U64 N) (input : Nat)
    (term : Nat → Nat) (offset : Nat)
    (a : Std.Array Std.U64 N) (carry : Std.U64) (j : Nat) : Prop :=
  value a + radix ^ (offset + j) * carry.val =
      input + radix ^ offset * decode term j ∧
    ∀ k, offset + j ≤ k → digit a k = digit initial k

private theorem scan_start {N : Std.Usize} (a : Std.Array Std.U64 N)
    (term : Nat → Nat) (offset : Nat) :
    Scan a (value a) term offset a 0#u64 0 := by
  simp [Scan, decode]

private theorem scan_write {N : Std.Usize} {initial a : Std.Array Std.U64 N}
    {input offset j : Nat} {term : Nat → Nat} {carry lo hi : Std.U64} {i : Std.Usize}
    (hs : Scan initial input term offset a carry j)
    (hiIndex : i.val = offset + j) (hin : i.val < N.val)
    (hw : lo.val + radix * hi.val = digit a i.val + term j + carry.val) :
    Scan initial input term offset (a.set i lo) hi (j + 1) := by
  rcases hs with ⟨hs, htail⟩
  have hset := value_set a i lo hin
  have hw' := congrArg (fun n => radix ^ (offset + j) * n) hw
  change radix ^ (offset + j) * _ = radix ^ (offset + j) * _ at hw'
  rw [hiIndex] at hset
  rw [hiIndex] at hw'
  simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ] at hw'
  constructor
  · simp only [decode, Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, Nat.add_succ]
    omega
  · intro k hk
    rw [digit_set_other a i lo (by omega), htail k (by omega)]

private theorem usize_lt (i j : Std.Usize) : i < j ↔ i.val < j.val := Iff.rfl

private theorem next_index (i : Std.Usize) (h : i.val < Usize.max) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  spec_exists (Usize.add_spec (by change i.val + 1 ≤ Usize.max; omega))

private theorem seven_le_usize : 7 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

private theorem add_limbs_spec (a b : scalar.Scalar) :
    scalar.add_limbs a b ⦃ r => toNatRust r = (toNatRust a + toNatRust b) % (radix ^ 7) ⦄ := by
  let zero := Std.Array.repeat 7#usize 0#u64
  let term := fun j => digit a j + digit b j
  unfold scalar.add_limbs scalar.add_limbs_loop
  apply loop.spec_decr_nat
    (fun (_, _, i) => 7 - i.val)
    (fun (c, p, i) => i.val ≤ 7 ∧ Scan zero 0 term 0 p c i.val)
  · rintro ⟨carry, p, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · obtain ⟨r, ha, hw⟩ := spec_exists (adc_spec a.val[i.val]! b.val[i.val]! carry)
      rcases r with ⟨lo, c⟩
      obtain ⟨j, hj, hjv⟩ := next_index i (by have := seven_le_usize; omega)
      have hp : digit p i.val = 0 := (hs.2 _ (by omega)).trans (digit_repeat _ hi)
      have hstep := scan_write hs (i := i) (by simp) hi (lo := lo) (hi := c)
        (by rw [hp, Nat.zero_add]; exact hw)
      simp +zetaHave only [scalar.add_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_true, read_eq a i hi, read_eq b i hi, ha, bind_ok]
      change spec (Std.bind (p.update i lo) (fun p' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (c, p', j'))))) _
      rw [update_eq p i lo hi, bind_ok, hj, bind_ok, spec_ok]
      exact ⟨⟨by change j.val ≤ 7; omega, by simpa only [Prod.snd, hjv] using hstep⟩, by change 7 - j.val < 7 - i.val; omega⟩
    · have he : i.val = 7 := by omega
      have hs := hs.1
      simp only [he, Nat.zero_add, Nat.pow_zero, Nat.one_mul, term, decode_add] at hs
      have hp := prefix_lt p 7
      simp +zetaHave only [scalar.add_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_false, spec_ok]
      change value p = (value a + value b) % radix ^ 7
      change value p + radix ^ 7 * carry.val = value a + value b at hs
      change value p < radix ^ 7 at hp
      rw [← hs, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp]
  · refine ⟨by decide, ?_⟩
    change Scan zero 0 term 0 zero 0#u64 0
    simp [Scan, zero, value_repeat, decode]

theorem rust_scalar_from_u64_spec (v : Std.U64) :
    ∃ r, scalar.Scalar.from_u64 v = ok r ∧ ValidRust r ∧ toNatRust r = v.val := by
  let r := Std.Array.make 7#usize [v, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]
  have hr : toNatRust r = v.val := by
    change decode (digit r) 7 = _
    simp [decode, digit, r]
  refine ⟨r, rfl, ?_, hr⟩
  rw [ValidRust, hr]
  exact Nat.lt_trans (limb_lt v) (by decide : radix < order)

-- Rust uses two wrapping subtractions and combines their borrow flags.
private theorem sub_word (a b : Std.U64) (borrow : Bool) :
    let (d, b1) := core.num.U64.overflowing_sub a b
    let (r, b2) := core.num.U64.overflowing_sub d (core.convert.num.FromU64Bool.from borrow)
    r.val + b.val + borrow.toNat = a.val + radix * (b1 || b2).toNat := by
  let d := core.num.U64.overflowing_sub a b
  let c := core.convert.num.FromU64Bool.from borrow
  let r := core.num.U64.overflowing_sub d.1 c
  change r.1.val + b.val + borrow.toNat = a.val + radix * (d.2 || r.2).toNat
  have hc : c.val = borrow.toNat := by cases borrow <;> rfl
  rw [← hc]
  have h1 := core.num.U64.overflowing_sub_eq a b
  have h2 := core.num.U64.overflowing_sub_eq d.1 c
  have hsize : UScalar.size .U64 = radix := by
    rw [UScalar.size_UScalarTyU64, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    decide
  simp +zetaHave only [hsize] at h1 h2
  change (if a.val < b.val then d.1.val + b.val = a.val + radix ∧ d.2 = true
    else d.1.val = a.val - b.val ∧ d.2 = false) at h1
  change (if d.1.val < c.val then r.1.val + c.val = d.1.val + radix ∧ r.2 = true
    else r.1.val = d.1.val - c.val ∧ r.2 = false) at h2
  have hb := limb_lt b
  have hbc : c.val ≤ 1 := by rw [hc]; cases borrow <;> decide
  split at h1 <;> split at h2 <;> obtain ⟨he1, hd⟩ := h1 <;> obtain ⟨he2, hr⟩ := h2
  all_goals simp only [hd, hr, Bool.or_true, Bool.true_or, Bool.false_or, Bool.toNat, Bool.cond_true, Bool.cond_false]
  all_goals omega

private theorem sub_loop_spec (a b : scalar.Scalar) :
    scalar.sub_limbs_loop a b false (Std.Array.repeat 7#usize 0#u64) 0#usize ⦃ r =>
      value r.2 + value b = value a + radix ^ 7 * r.1.toNat ⦄ := by
  unfold scalar.sub_limbs_loop
  apply loop.spec_decr_nat
    (fun (_, _, i) => 7 - i.val)
    (fun (c, p, i) => i.val ≤ 7 ∧
      decode (digit p) i.val + decode (digit b) i.val =
        decode (digit a) i.val + radix ^ i.val * c.toNat)
  · rintro ⟨borrow, p, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · let first := core.num.U64.overflowing_sub a.val[i.val]! b.val[i.val]!
      let second := core.num.U64.overflowing_sub first.1 (core.convert.num.FromU64Bool.from borrow)
      obtain ⟨j, hj, hjv⟩ := next_index i (by have := seven_le_usize; omega)
      have hprefix : decode (digit (p.set i second.1)) i.val = decode (digit p) i.val :=
        decode_congr (fun k hk => digit_set_other p i second.1 (by omega))
      have hw := sub_word a.val[i.val]! b.val[i.val]! borrow
      change second.1.val + digit b i.val + borrow.toNat =
        digit a i.val + radix * (first.2 || second.2).toNat at hw
      have hw' := congrArg (fun n => radix ^ i.val * n) hw
      change radix ^ i.val * _ = radix ^ i.val * _ at hw'
      simp only [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_succ, Nat.succ_eq_add_one] at hw'
      simp +zetaHave only [scalar.sub_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_true, read_eq a i hi, read_eq b i hi, lift, bind_ok]
      change spec (Std.bind (p.update i second.1) (fun p' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (first.2 || second.2, p', j'))))) _
      rw [update_eq p i second.1 hi, bind_ok, hj, bind_ok, spec_ok]
      refine ⟨⟨by change j.val ≤ 7; omega, ?_⟩, by change 7 - j.val < 7 - i.val; omega⟩
      change decode (digit (p.set i second.1)) j.val + _ =
        _ + radix ^ j.val * (first.2 || second.2).toNat
      rw [hjv, decode, decode, decode, hprefix, digit_set_self p i second.1 hi]
      omega
    · have he : i.val = 7 := by omega
      simp +zetaHave only [scalar.sub_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_false, spec_ok]
      change decode (digit p) 7 + decode (digit b) 7 =
        decode (digit a) 7 + radix ^ 7 * borrow.toNat
      rw [he] at hs
      exact hs
  · exact ⟨by decide, rfl⟩

private def choice (b : Bool) : subtle.Choice := core.convert.num.FromU8Bool.from b

private theorem sub_limbs_spec (a b : scalar.Scalar) :
    scalar.sub_limbs a b ⦃ r => ∃ borrow : Bool, r.2 = choice borrow ∧
      value r.1 + value b = value a + radix ^ 7 * borrow.toNat ⦄ := by
  obtain ⟨r, hr, he⟩ := spec_exists (sub_loop_spec a b)
  rcases r with ⟨borrow, d⟩
  simp only [scalar.sub_limbs, hr, bind_ok]
  change spec (do
    let b ← lift (core.convert.num.FromU8Bool.from borrow)
    let c ← subtle.Choice.Insts.CoreConvertFromU8.from b
    ok (d, c)) _
  simp only [lift, subtle.Choice.Insts.CoreConvertFromU8.from, bind_ok, spec_ok]
  exact ⟨borrow, rfl, he⟩

private theorem select_limb (a b : Std.U64) (borrow : Bool) :
    U64.Insts.SubtleConditionallySelectable.conditional_select a b (choice borrow) =
      ok (if borrow then b else a) := by
  cases borrow <;> rfl

private theorem word_set_self {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) (h : i.val < N.val) : (a.set i x).val[i.val]! = x := by
  simpa only [Std.Array.getElem!_Nat_eq] using
    Std.Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, by simpa using h⟩

private theorem word_set_other {N : Std.Usize} (a : Std.Array Std.U64 N) (i : Std.Usize)
    (x : Std.U64) {j : Nat} (h : i.val ≠ j) : (a.set i x).val[j]! = a.val[j]! := by
  simpa only [Std.Array.getElem!_Nat_eq] using Std.Array.getElem!_Nat_set_ne a i j x h

private theorem fill_loop_spec
    (body : scalar.Scalar × Std.Usize → Result (ControlFlow (scalar.Scalar × Std.Usize) scalar.Scalar))
    (target initial : scalar.Scalar)
    (hstep : ∀ p i, i.val < 7 → ∀ j : Std.Usize, i + 1#usize = ok j →
      body (p, i) = ok (cont (p.set i target.val[i.val]!, j)))
    (hdone : ∀ p i, ¬ i.val < 7 → body (p, i) = ok (done p)) :
    loop body (initial, 0#usize) ⦃ r => r = target ⦄ := by
  apply loop.spec_decr_nat (fun (_, i) => 7 - i.val)
    (fun (p, i) => i.val ≤ 7 ∧ ∀ k < i.val, p.val[k]! = target.val[k]!)
  · rintro ⟨p, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · obtain ⟨j, hj, hjv⟩ := next_index i (by have := seven_le_usize; omega)
      rw [hstep p i hi j hj, spec_ok]
      refine ⟨⟨by omega, ?_⟩, by change 7 - j.val < 7 - i.val; omega⟩
      intro k hk
      by_cases he : i.val = k
      · subst k
        exact word_set_self p i _ hi
      · rw [word_set_other p i _ he, hs k (by omega)]
    · rw [hdone p i hi, spec_ok]
      apply Std.Array.ext
      apply List.ext_getElem
      · simp
      · intro k hp ht
        rw [← getElem!_pos p.val k hp, ← getElem!_pos target.val k ht]
        apply hs
        rw [Std.Array.property] at hp
        change k < 7 at hp
        omega
  · exact ⟨by decide, fun _ h => (Nat.not_lt_zero _ h).elim⟩

private theorem subtract_q_loop_spec (a d : scalar.Scalar) (borrow : Bool) :
    scalar.subtract_q_loop a d (choice borrow) (Std.Array.repeat 7#usize 0#u64) 0#usize
      ⦃ r => r = if borrow then a else d ⦄ := by
  unfold scalar.subtract_q_loop
  apply fill_loop_spec
  · intro p i hi j hj
    change scalar.subtract_q_loop.body a d (choice borrow) p i = _
    simp +zetaHave only [scalar.subtract_q_loop.body, usize_lt, show (7#usize).val = 7 from rfl, hi, ite_true,
      read_eq a i hi, read_eq d i hi, bind_ok, select_limb]
    cases borrow <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      update_eq p i _ hi, hj, bind_ok]
  · intro p i hi
    simp +zetaHave only [scalar.subtract_q_loop.body, usize_lt, show (7#usize).val = 7 from rfl, hi, ite_false]

private theorem correction_loop_spec (borrow : Bool) :
    scalar.Scalar.sub_loop (choice borrow) (Std.Array.repeat 7#usize 0#u64) 0#usize
      ⦃ r => r = if borrow then scalar.Q else Std.Array.repeat 7#usize 0#u64 ⦄ := by
  unfold scalar.Scalar.sub_loop
  apply fill_loop_spec
  · intro p i hi j hj
    have hzero : (Std.Array.repeat 7#usize 0#u64).val[i.val]! = 0#u64 := by
      simp only [Std.Array.repeat_val, show (7#usize).val = 7 from rfl]
      have h : i.val < (List.replicate 7 0#u64).length := by simpa using hi
      rw [getElem!_pos (List.replicate 7 0#u64) i.val h, List.getElem_replicate]
    change scalar.Scalar.sub_loop.body (choice borrow) p i = _
    simp +zetaHave only [scalar.Scalar.sub_loop.body, usize_lt, show (7#usize).val = 7 from rfl, hi, ite_true,
      read_eq scalar.Q i hi, bind_ok, select_limb]
    cases borrow <;> simp only [Bool.false_eq_true, ite_false, ite_true,
      hzero, update_eq p i _ hi, hj, bind_ok]
  · intro p i hi
    simp +zetaHave only [scalar.Scalar.sub_loop.body, usize_lt, show (7#usize).val = 7 from rfl, hi, ite_false]

private theorem q_value : value scalar.Q = order := by
  rw [scalar.Q]
  decide

private theorem subtract_q_spec (a : scalar.Scalar) (ha : value a < 2 * order) :
    scalar.subtract_q a ⦃ r => value r = value a % order ⦄ := by
  obtain ⟨r, hr, borrow, hc, he⟩ := spec_exists (sub_limbs_spec a scalar.Q)
  rcases r with ⟨d, c⟩
  change c = choice borrow at hc
  subst c
  change value d + value scalar.Q = _ at he
  rw [q_value] at he
  obtain ⟨out, hout, hsel⟩ := spec_exists (subtract_q_loop_spec a d borrow)
  simp only [scalar.subtract_q, hr, bind_ok]
  change spec (scalar.subtract_q_loop a d (choice borrow) (Std.Array.repeat 7#usize 0#u64) 0#usize) _
  rw [hout, spec_ok]
  have hd : value d < radix ^ 7 := prefix_lt d 7
  cases borrow
  · change value d + order = value a at he
    change out = d at hsel
    have hq : order ≤ value a := by omega
    have hd' : value d = value a - order := by omega
    rw [hsel, hd', Nat.mod_eq_sub_mod hq, Nat.mod_eq_of_lt (by omega : value a - order < order)]
  · change value d + order = value a + radix ^ 7 at he
    change out = a at hsel
    have hq : value a < order := by omega
    rw [hsel, Nat.mod_eq_of_lt hq]

theorem rust_scalar_add_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.add a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + toNatRust b) % Curve448Math.q := by
  have hs : value a + value b < 2 * order := by
    change value a < order at ha
    change value b < order at hb
    omega
  obtain ⟨s, hs', hsv⟩ := spec_exists (add_limbs_spec a b)
  have hrange : 2 * order ≤ radix ^ 7 := by decide
  change value s = (value a + value b) % radix ^ 7 at hsv
  rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hs hrange)] at hsv
  obtain ⟨r, hr, hrv⟩ := spec_exists (subtract_q_spec s (hsv ▸ hs))
  have he : toNatRust r = (toNatRust a + toNatRust b) % order := hrv.trans (congrArg (· % order) hsv)
  exact ⟨r, by simp +zetaHave only [scalar.Scalar.add, hs', hr, bind_ok], by rw [ValidRust, he]; exact Nat.mod_lt _ Curve448Math.q_pos, he⟩

theorem rust_scalar_sub_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.sub a b = ok r ∧ ValidRust r ∧
      (toNatRust r + toNatRust b) % Curve448Math.q = toNatRust a % Curve448Math.q := by
  change value a < order at ha
  change value b < order at hb
  obtain ⟨r, hr, borrow, hc, he⟩ := spec_exists (sub_limbs_spec a b)
  rcases r with ⟨d, c⟩
  change c = choice borrow at hc
  subst c
  obtain ⟨corr, hcorr, hsel⟩ := spec_exists (correction_loop_spec borrow)
  obtain ⟨out, hout, hval⟩ := spec_exists (add_limbs_spec d corr)
  refine ⟨out, ?_, ?_⟩
  · simp only [scalar.Scalar.sub, hr, bind_ok]
    change (do
      let correction ← scalar.Scalar.sub_loop (choice borrow) (Std.Array.repeat 7#usize 0#u64) 0#usize
      let a ← scalar.add_limbs d correction
      ok a) = ok out
    simp only [hcorr, hout, bind_ok]
  · change value out < order ∧
      (value out + value b) % order = value a % order
    change value out = (value d + value corr) % radix ^ 7 at hval
    change value d + value b = value a + radix ^ 7 * borrow.toNat at he
    have hd : value d < radix ^ 7 := prefix_lt d 7
    cases borrow
    · change value d + value b = value a at he
      change corr = Std.Array.repeat 7#usize 0#u64 at hsel
      have hc0 : value corr = 0 := by rw [hsel, value_repeat]
      rw [hc0, Nat.add_zero, Nat.mod_eq_of_lt hd] at hval
      exact ⟨by omega, by rw [hval, he]⟩
    · change value d + value b = value a + radix ^ 7 at he
      change corr = scalar.Q at hsel
      have hcq : value corr = order := by rw [hsel, q_value]
      have hsum : value d + value corr = (order + value a - value b) + radix ^ 7 := by omega
      have hlt : order + value a - value b < order := by omega
      have hq : order < radix ^ 7 := by decide
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (Nat.lt_trans hlt hq)] at hval
      refine ⟨by rw [hval]; exact hlt, ?_⟩
      rw [hval, Nat.sub_add_cancel (by omega), Nat.add_comm order, Nat.add_mod_right]

theorem rust_scalar_neg_spec {a : scalar.Scalar} (ha : ValidRust a) :
    ∃ r, scalar.Scalar.neg a = ok r ∧ ValidRust r ∧
      (toNatRust r + toNatRust a) % Curve448Math.q = 0 := by
  obtain ⟨z, hz, hv, he⟩ := rust_scalar_from_u64_spec 0#u64
  obtain ⟨r, hr, hrv, hm⟩ := rust_scalar_sub_spec hv ha
  refine ⟨r, ?_, hrv, by simpa only [he, show (0#u64).val = 0 from rfl, Nat.zero_mod] using hm⟩
  simp +zetaHave only [scalar.Scalar.neg, scalar.Scalar.ZERO, hz, bind_ok,
    scalar.Scalar.Insts.CoreOpsArithSubShared0ScalarScalar.sub, hr]

private abbrev widen := core.convert.num.FromU128U64.from

-- The largest word is (radix - 1)^2 + 2 * (radix - 1) = radix^2 - 1.
private theorem mac128 (a b acc carry : Std.U64) :
    ∃ prod sum word : Std.U128,
      widen a * widen b = ok prod ∧
      prod + widen acc = ok sum ∧ widen acc + prod = ok sum ∧
      sum + widen carry = ok word ∧ word.val = a.val * b.val + acc.val + carry.val := by
  have hprod := Nat.mul_le_mul (U64.le_max a) (U64.le_max b)
  have hacc := U64.le_max acc
  have hcarry := U64.le_max carry
  have hmax : (widen a).val * (widen b).val ≤ U128.max := by
    simp only [core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨prod, hp, hpv⟩ := spec_exists (U128.mul_spec hmax)
  change prod.val = _ at hpv
  simp only [core.convert.num.FromU128U64.from_val_eq] at hpv
  have hmax₁ : prod.val + (widen acc).val ≤ U128.max := by
    simp only [hpv, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨sum, hs, hsv⟩ := spec_exists (U128.add_spec hmax₁)
  obtain ⟨sum', hs', hsv'⟩ := spec_exists
    (U128.add_spec (by rw [Nat.add_comm]; exact hmax₁ :
      (widen acc).val + prod.val ≤ U128.max))
  have he : sum' = sum := by
    apply UScalar.eq_of_val_eq
    exact hsv'.trans ((Nat.add_comm ..).trans hsv.symm)
  subst sum'
  change sum.val = _ at hsv
  simp only [hpv, core.convert.num.FromU128U64.from_val_eq] at hsv
  have hmax₂ : sum.val + (widen carry).val ≤ U128.max := by
    simp only [hsv, core.convert.num.FromU128U64.from_val_eq, U128.max_eq]
    omega
  obtain ⟨word, hw, hwv⟩ := spec_exists (U128.add_spec hmax₂)
  change word.val = _ at hwv
  simp only [hsv, core.convert.num.FromU128U64.from_val_eq] at hwv
  exact ⟨prod, sum, word, hp, hs, hs', hw, hwv⟩

private theorem usize_max (n : Std.Usize) : n.val ≤ Usize.max := by
  have h := n.hBounds
  rw [Usize.max, Usize.numBits]
  omega

private theorem add_index {i j : Std.Usize} (h : i.val + j.val ≤ Usize.max) :
    ∃ k, i + j = ok k ∧ k.val = i.val + j.val :=
  spec_exists (Usize.add_spec h)

private theorem schoolbook_row_spec {B N : Std.Usize} (b : Std.Array Std.U64 B)
    (p : Std.Array Std.U64 N) (i : Std.Usize) (a : Std.U64) (hfit : i.val + B.val < N.val) :
    scalar.schoolbook_mul_loop0_loop0 b p i a 0#u64 0#usize ⦃ r =>
      Scan p (value p) (fun j => a.val * digit b j) i.val r.1 r.2 B.val ⦄ := by
  unfold scalar.schoolbook_mul_loop0_loop0
  apply loop.spec_decr_nat
    (fun (_, _, j) => B.val - j.val)
    (fun (out, carry, j) => j.val ≤ B.val ∧
      Scan p (value p) (fun k => a.val * digit b k) i.val out carry j.val)
  · rintro ⟨out, carry, j⟩ ⟨hjb, hs⟩
    by_cases hj : j.val < B.val
    · have hn := usize_max N
      obtain ⟨k, hk, hkv⟩ := add_index (i := i) (j := j) (by omega)
      have hkn : k.val < N.val := by omega
      obtain ⟨j', hj', hjv⟩ := next_index j (by omega)
      obtain ⟨prod, sum, word, hprod, hsum, _, hw, hwv⟩ :=
        mac128 a b.val[j.val]! out.val[k.val]! carry
      obtain ⟨hi, hshift, hhiv⟩ := carry128 word
      let lo := UScalar.cast .U64 word
      let c := UScalar.cast .U64 hi
      have hsplit : lo.val + radix * c.val =
          a.val * digit b j.val + digit out k.val + carry.val := split_word hwv hhiv
      have hstep := scan_write hs hkv hkn (lo := lo) (hi := c)
        (by rw [Nat.add_comm (digit out k.val)]; exact hsplit)
      simp +zetaHave only [scalar.schoolbook_mul_loop0_loop0.body, usize_lt, hj, ite_true,
        lift, read_eq b j hj, hprod, hk, read_eq out k hkn, hsum, hw, bind_ok]
      change spec (do
        let p' ← out.update k lo
        let hi' ← word >>> 64#i32
        let j' ← j + 1#usize
        ok (cont (p', UScalar.cast .U64 hi', j'))) _
      simp only [update_eq out k lo hkn, hshift, hj', bind_ok, spec_ok]
      exact ⟨⟨by omega, by simpa only [hjv] using hstep⟩,
        by omega⟩
    · have he : j.val = B.val := by omega
      simp only [scalar.schoolbook_mul_loop0_loop0.body, usize_lt, hj, ite_false, spec_ok]
      exact he ▸ hs
  · exact ⟨Nat.zero_le _, scan_start p _ _⟩

theorem schoolbook_spec {A B N : Std.Usize} (start stop : Std.Usize)
    (a : Std.Array Std.U64 A) (b : Std.Array Std.U64 B)
    (hstart : start.val ≤ stop.val) (hstop : stop.val ≤ A.val)
    (hfit : stop.val - start.val + B.val ≤ N.val) :
    scalar.schoolbook_mul N start stop a b ⦃ p =>
      value p = decode (fun j => digit a (start.val + j)) (stop.val - start.val) * value b ⦄ := by
  let rows := stop.val - start.val
  obtain ⟨count, hcount, hcountv, _⟩ := spec_exists (Usize.sub_spec hstart)
  change count.val = rows at hcountv
  unfold scalar.schoolbook_mul scalar.schoolbook_mul_loop0
  apply loop.spec_decr_nat
    (fun (_, i) => rows - i.val)
    (fun (p, i) => i.val ≤ rows ∧
      value p = decode (fun j => digit a (start.val + j)) i.val * value b ∧
      ∀ k, i.val + B.val ≤ k → k < N.val → digit p k = 0)
  · rintro ⟨p, i⟩ ⟨hib, hp, htail⟩
    by_cases hi : i.val < rows
    · have hn := usize_max N
      have hstopmax := usize_max stop
      obtain ⟨ai, hai, haiv⟩ := add_index (i := start) (j := i) (by dsimp [rows] at hi; omega)
      have hain : ai.val < A.val := by dsimp [rows] at hi; omega
      obtain ⟨k, hk, hkv⟩ := add_index (i := i) (j := B) (by omega)
      have hkn : k.val < N.val := by omega
      obtain ⟨j, hj, hjv⟩ := next_index i (by omega)
      let al := a.val[ai.val]!
      obtain ⟨out, hout, hscan⟩ := spec_exists (schoolbook_row_spec b p i al (by omega))
      rcases out with ⟨p', carry⟩
      obtain ⟨hval, hunchanged⟩ := hscan
      -- Previous rows cannot have written to i+B. The inner loop can read
      -- and update their carry slots, but leaves the current carry slot zero.
      have hz : digit p' k.val = 0 := (hunchanged _ (by omega)).trans (htail _ (by omega) hkn)
      have hwrite := value_set p' k carry hkn
      rw [hz, Nat.mul_zero, Nat.add_zero, hkv] at hwrite
      have hrow : decode (fun j => al.val * digit b j) B.val = al.val * value b :=
        decode_mul (digit b) al.val B.val
      simp only [hrow] at hval
      have hal : al.val = digit a (start.val + i.val) := by
        change digit a ai.val = _
        rw [haiv]
      simp +zetaHave only [scalar.schoolbook_mul_loop0.body, hcount, bind_ok, usize_lt,
        hcountv, hi, ite_true, hai, read_eq a ai hain]
      change spec (do
        let (p', c) ← scalar.schoolbook_mul_loop0_loop0 b p i al 0#u64 0#usize
        let slot ← i + B
        let p'' ← p'.update slot c
        let j' ← i + 1#usize
        ok (cont (p'', j'))) _
      simp only [hout, bind_ok]
      change spec (Std.bind (i + B) (fun slot =>
        Std.bind (p'.update slot carry) (fun p'' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (p'', j')))))) _
      rw [hk, bind_ok, update_eq p' k carry hkn, bind_ok, hj, bind_ok, spec_ok]
      refine ⟨⟨by change j.val ≤ rows; omega, ?_, ?_⟩, by change rows - j.val < rows - i.val; omega⟩
      · change value (p'.set k carry) = decode (fun z => digit a (start.val + z)) j.val * value b
        rw [hjv, decode, Nat.add_mul, ← hal]
        calc
          _ = value p' + radix ^ (i.val + B.val) * carry.val := hwrite
          _ = value p + radix ^ i.val * (al.val * value b) := hval
          _ = _ := by rw [hp, Nat.mul_assoc]
      · intro l hl hln
        change j.val + B.val ≤ l at hl
        rw [digit_set_other p' k carry (by omega), hunchanged l (by omega)]
        exact htail l (by omega) hln
    · have he : i.val = rows := by omega
      simp only [scalar.schoolbook_mul_loop0.body, hcount, bind_ok, usize_lt, hcountv, hi,
        ite_false, spec_ok]
      rwa [he] at hp
  · refine ⟨Nat.zero_le _, ?_, ?_⟩
    · rw [show (0#usize).val = 0 from rfl, decode, Nat.zero_mul]
      exact value_repeat _
    · exact fun k _ hk => digit_repeat k hk

private def lowTerm {A : Std.Usize} (a : Std.Array Std.U64 A) (i : Nat) : Nat :=
  if i < 7 then digit a i else 0

private theorem decode_lowTerm {A : Std.Usize} (a : Std.Array Std.U64 A) {n : Nat} (h : 7 ≤ n) :
    decode (lowTerm a) n = decode (digit a) 7 := by
  rw [← Nat.add_sub_of_le h, decode_split]
  have hlow : decode (lowTerm a) 7 = decode (digit a) 7 :=
    decode_congr (fun i hi => ite_eq_left hi)
  have hhigh : decode (fun j => lowTerm a (7 + j)) (n - 7) = 0 :=
    (decode_congr (fun _ _ => ite_eq_right (by omega))).trans (decode_zero _)
  rw [hlow, hhigh, Nat.mul_zero, Nat.add_zero]

private theorem fold_low_loop_spec {A N : Std.Usize} (a : Std.Array Std.U64 A)
    (p : Std.Array Std.U64 N) (ha : 7 ≤ A.val) (hn : 7 ≤ N.val) :
    scalar.fold_448_loop0 a p 0#u64 0#usize ⦃ r =>
      r.2.2.val = 7 ∧ Scan p (value p) (lowTerm a) 0 r.1 r.2.1 r.2.2.val ⦄ := by
  unfold scalar.fold_448_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => 7 - i.val)
    (fun (out, carry, i) => i.val ≤ 7 ∧ Scan p (value p) (lowTerm a) 0 out carry i.val)
  · rintro ⟨out, carry, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · have hia : i.val < A.val := by omega
      have hin : i.val < N.val := by omega
      obtain ⟨r, hr, hw⟩ := spec_exists (adc_spec out.val[i.val]! a.val[i.val]! carry)
      rcases r with ⟨lo, c⟩
      obtain ⟨j, hj, hjv⟩ := next_index i (by have := seven_le_usize; omega)
      have hs' := scan_write hs (i := i) (by simp) hin (lo := lo) (hi := c)
        (by rw [lowTerm, ite_eq_left hi]; exact hw)
      simp only [scalar.fold_448_loop0.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_true, read_eq out i hin, read_eq a i hia, hr, bind_ok]
      change spec (Std.bind (out.update i lo) (fun out' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (out', c, j'))))) _
      rw [update_eq out i lo hin, bind_ok, hj, bind_ok, spec_ok]
      exact ⟨⟨by change j.val ≤ 7; omega, by simpa only [Prod.snd, hjv] using hs'⟩,
        by change 7 - j.val < 7 - i.val; omega⟩
    · simp only [scalar.fold_448_loop0.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_false, spec_ok]
      exact ⟨by omega, hs⟩
  · exact ⟨by decide, scan_start p _ _⟩

private theorem fold_high_loop_spec {A N : Std.Usize} {a : Std.Array Std.U64 A}
    {p out : Std.Array Std.U64 N} {carry : Std.U64} {i : Std.Usize} (hi : i.val = 7)
    (hn : 7 ≤ N.val) (hs : Scan p (value p) (lowTerm a) 0 out carry i.val) :
    scalar.fold_448_loop1 out carry i ⦃ r =>
      value r = (value p + decode (digit a) 7) % radix ^ N.val ⦄ := by
  unfold scalar.fold_448_loop1
  apply loop.spec_decr_nat (fun (_, _, j) => N.val - j.val)
    (fun (out, carry, j) =>
      (7 ≤ j.val ∧ j.val ≤ N.val) ∧ Scan p (value p) (lowTerm a) 0 out carry j.val)
  · rintro ⟨out', c, j⟩ ⟨⟨hjlo, hjhi⟩, hscan⟩
    by_cases hj : j.val < N.val
    · obtain ⟨r, hr, hw⟩ := spec_exists (adc_spec out'.val[j.val]! 0#u64 c)
      rcases r with ⟨lo, c'⟩
      obtain ⟨j', hj', hjv⟩ := next_index j (by have := usize_max N; omega)
      have hs' := scan_write hscan (i := j) (by simp) hj (lo := lo) (hi := c')
        (by rw [lowTerm, ite_eq_right (by omega)]; exact hw)
      simp only [scalar.fold_448_loop1.body, usize_lt, hj, ite_true, read_eq out' j hj, hr, bind_ok]
      change spec (Std.bind (out'.update j lo) (fun out'' =>
        Std.bind (j + 1#usize) (fun j' => ok (cont (out'', c', j'))))) _
      rw [update_eq out' j lo hj, bind_ok, hj', bind_ok, spec_ok]
      exact ⟨⟨⟨by change 7 ≤ j'.val; omega, by change j'.val ≤ N.val; omega⟩,
        by simpa only [Prod.snd, hjv] using hs'⟩,
        by change N.val - j'.val < N.val - j.val; omega⟩
    · have he : j.val = N.val := by omega
      have heq := hscan.1
      simp only [he, Nat.zero_add, Nat.pow_zero, Nat.one_mul, decode_lowTerm a hn] at heq
      simp only [scalar.fold_448_loop1.body, usize_lt, hj, ite_false, spec_ok]
      change value out' = _
      rw [← heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (prefix_lt out' N.val)]
  · exact ⟨⟨by omega, by omega⟩, hs⟩

private def foldNat (n base d : Nat) : Nat := n % base + n / base * d

private theorem split_at_word {A : Std.Usize} (a : Std.Array Std.U64 A) {n : Nat}
    (h : 7 ≤ n) :
    let lo := decode (digit a) 7
    let hi := decode (fun j => digit a (7 + j)) (n - 7)
    lo = decode (digit a) n % radix ^ 7 ∧ hi = decode (digit a) n / radix ^ 7 := by
  have he : decode (digit a) n = decode (digit a) 7 +
      radix ^ 7 * decode (fun j => digit a (7 + j)) (n - 7) := by
    conv_lhs => rw [← Nat.add_sub_of_le h, decode_split]
  have hlo := prefix_lt a 7
  constructor
  · rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]
  · rw [he, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]

private theorem four_c_value : value scalar.FOUR_C = fourDelta := by
  rw [scalar.FOUR_C]
  decide

private theorem c_value : value scalar.C = delta := by
  rw [scalar.C]
  decide

private theorem fold_448_spec {A : Std.Usize} (endIdx N : Std.Usize) (a : Std.Array Std.U64 A)
    (ha : 7 ≤ endIdx.val) (ha' : endIdx.val ≤ A.val)
    (hn : endIdx.val - 7 + 4 ≤ N.val) (hn₀ : 7 ≤ N.val)
    (hinput : decode (digit a) endIdx.val = value a)
    (hfit : foldNat (value a) (radix ^ 7) fourDelta < radix ^ N.val) :
    scalar.fold_448 endIdx N a ⦃ r => value r = foldNat (value a) (radix ^ 7) fourDelta ⦄ := by
  obtain ⟨p, hp, hpv⟩ := spec_exists (schoolbook_spec (N := N) 7#usize endIdx a scalar.FOUR_C ha ha' hn)
  obtain ⟨r, hr, hi, hs⟩ := spec_exists (fold_low_loop_spec a p (ha.trans ha') hn₀)
  rcases r with ⟨out, carry, i⟩
  obtain ⟨result, he, hv⟩ := spec_exists (fold_high_loop_spec hi hn₀ hs)
  obtain ⟨hlo, hhi⟩ := split_at_word a ha
  rw [hinput] at hlo hhi
  change value p = decode (fun j => digit a (7 + j)) (endIdx.val - 7) * value scalar.FOUR_C at hpv
  rw [hhi, four_c_value] at hpv
  change value result = _ at hv
  rw [hpv, hlo, Nat.add_comm] at hv
  change value result = foldNat (value a) (radix ^ 7) fourDelta % radix ^ N.val at hv
  rw [Nat.mod_eq_of_lt hfit] at hv
  simp only [scalar.fold_448, hp, hr, bind_ok]
  change spec (scalar.fold_448_loop1 out carry i) _
  rw [he, spec_ok]
  exact hv

private theorem reduce_loop_spec (high : Std.U64) (p : scalar.Scalar) :
    scalar.reduce_wide_loop high p 0#u64 0#usize ⦃ r =>
      value r = (value p + high.val * delta) % radix ^ 7 ⦄ := by
  let term := fun j => high.val * digit scalar.C j
  unfold scalar.reduce_wide_loop
  apply loop.spec_decr_nat (fun (_, _, i) => 7 - i.val)
    (fun (out, carry, i) => i.val ≤ 7 ∧ Scan p (value p) term 0 out carry i.val)
  · rintro ⟨out, carry, i⟩ ⟨hib, hs⟩
    by_cases hi : i.val < 7
    · obtain ⟨prod, sum, word, hprod, _, hsum, hw, hwv⟩ :=
        mac128 high scalar.C.val[i.val]! out.val[i.val]! carry
      obtain ⟨top, hshift, htop⟩ := carry128 word
      let lo := UScalar.cast .U64 word
      let c := UScalar.cast .U64 top
      have hsplit : lo.val + radix * c.val =
          high.val * digit scalar.C i.val + digit out i.val + carry.val := split_word hwv htop
      obtain ⟨j, hj, hjv⟩ := next_index i (by have := seven_le_usize; omega)
      have hs' := scan_write hs (i := i) (by simp) hi (lo := lo) (hi := c)
        (by rw [Nat.add_comm (digit out i.val)]; exact hsplit)
      simp only [scalar.reduce_wide_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_true, lift, read_eq out i hi, read_eq scalar.C i hi,
        hprod, hsum, hw, hshift, bind_ok]
      change spec (Std.bind (out.update i lo) (fun out' =>
        Std.bind (i + 1#usize) (fun j' => ok (cont (out', c, j'))))) _
      rw [update_eq out i lo hi, bind_ok, hj, bind_ok, spec_ok]
      exact ⟨⟨by change j.val ≤ 7; omega, by simpa only [Prod.snd, hjv] using hs'⟩,
        by change 7 - j.val < 7 - i.val; omega⟩
    · have he : i.val = 7 := by omega
      have hsum := hs.1
      simp only [he, Nat.zero_add, Nat.pow_zero, Nat.one_mul, term, decode_mul] at hsum
      change value out + radix ^ 7 * carry.val = value p + high.val * value scalar.C at hsum
      rw [c_value] at hsum
      simp only [scalar.reduce_wide_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
        hi, ite_false, spec_ok]
      have hout : value out < radix ^ 7 := prefix_lt out 7
      rw [← hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hout]
  · exact ⟨by decide, scan_start p _ _⟩

private theorem foldNat_lt (n base d k : Nat) (hbase : 0 < base)
    (hn : n < base * k) :
    foldNat n base d < base + k * d :=
  Nat.add_lt_add_of_lt_of_le (Nat.mod_lt _ hbase)
    (Nat.mul_le_mul_right _ (Nat.le_of_lt (Nat.div_lt_of_lt_mul hn)))

private theorem foldNat_mod (n base d k : Nat) (hbase : k * order + d = base) :
    foldNat n base d % order = n % order := by
  have he : foldNat n base d + order * (k * (n / base)) = n := by
    calc
      _ = n % base + (k * order + d) * (n / base) := by unfold foldNat; ring
      _ = n := by rw [hbase, Nat.mod_add_div]
  rw [← Nat.add_mul_mod_self_left (foldNat n base d) order (k * (n / base)), he]

private theorem fold448_mod (n : Nat) : foldNat n (radix ^ 7) fourDelta % order = n % order :=
  foldNat_mod _ _ _ 4 Curve448Math.four_q_add_fourC

private theorem fold446_mod (n : Nat) : foldNat n (2 ^ 446) delta % order = n % order :=
  foldNat_mod _ _ _ 1 (by simpa using Curve448Math.q_add_c)

private theorem wide_lt (x : Std.Array Std.U64 15#usize) (h : x.val[14]!.val < 2 ^ 16) :
    wideToNatRust x < 2 ^ 912 := by
  have hlo := prefix_lt x 14
  change decode (digit x) 15 < 2 ^ 912
  rw [decode]
  change digit x 14 < 2 ^ 16 at h
  omega

private theorem mask62_eq : scalar.MASK_62 = ok 4611686018427387903#u64 := by
  unfold scalar.MASK_62
  obtain ⟨x, hshift, hx, _⟩ :=
    spec_exists (U64.ShiftLeft_IScalar_spec 1#u64 62#i32 (by decide) (by decide))
  have hv : x.val = (4611686018427387904#u64).val := by
    rw [hx, U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
    decide
  have he := UScalar.eq_of_val_eq hv
  rw [hshift, he, bind_ok]
  obtain ⟨y, hsub, hy, _⟩ := spec_exists
    (U64.sub_spec (x := 4611686018427387904#u64) (y := 1#u64) (by decide))
  have hyv : y.val = (4611686018427387903#u64).val := hy
  rw [hsub, UScalar.eq_of_val_eq hyv]

private abbrev clipped (a : Std.Array Std.U64 8#usize) (mask : Std.U64) : scalar.Scalar :=
  Std.Array.make 7#usize [a.val[0]!, a.val[1]!, a.val[2]!, a.val[3]!, a.val[4]!, a.val[5]!,
    a.val[6]! &&& mask]

private theorem clip_value (a : Std.Array Std.U64 8#usize) :
    value (clipped a 4611686018427387903#u64) =
      decode (digit a) 6 + radix ^ 6 * (digit a 6 % 2 ^ 62) := by
  change decode (digit (clipped a 4611686018427387903#u64)) 7 = _
  rw [decode]
  have hlow : decode (digit (clipped a 4611686018427387903#u64)) 6 = decode (digit a) 6 := by
    apply decode_congr
    intro i hi
    have h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    rcases h with h|h|h|h|h|h <;> subst i <;> simp [digit, clipped]
  rw [hlow]
  have htop : digit (clipped a 4611686018427387903#u64) 6 =
      (digit a 6 &&& (2 ^ 62 - 1)) := by
    simp only [digit, clipped, Std.Array.make_val]
    change (UScalar.and a.val[6]! 4611686018427387903#u64).val = _
    rw [UScalar.and, UScalar.val, BitVec.toNat_and, UScalar.bv_toNat]
    rfl
  rw [htop, Nat.and_two_pow_sub_one_eq_mod]

private theorem split_at_bit446 (a : Std.Array Std.U64 8#usize) (h : value a < 2 ^ 470) :
    ∃ u v : Std.U64,
      (a.val[6]! >>> 62#i32) = ok u ∧ (a.val[7]! <<< 2#i32) = ok v ∧
      (u ||| v).val = value a / 2 ^ 446 ∧
      value (clipped a 4611686018427387903#u64) = value a % 2 ^ 446 := by
  have ha : value a = decode (digit a) 6 + radix ^ 6 * digit a 6 + radix ^ 7 * digit a 7 := by
    change decode (digit a) 8 = _
    rw [decode, decode]
  have h7 : digit a 7 < 2 ^ 22 := by omega
  obtain ⟨u, hu, huv, _⟩ :=
    spec_exists (U64.ShiftRight_IScalar_spec a.val[6]! 62#i32 (by decide) (by decide))
  obtain ⟨v, hv, hvv, _⟩ :=
    spec_exists (U64.ShiftLeft_IScalar_spec a.val[7]! 2#i32 (by decide) (by decide))
  have huv' : u.val = digit a 6 / 2 ^ 62 := by
    rw [huv, Nat.shiftRight_eq_div_pow]
    rfl
  have hvv' : v.val = 2 ^ 2 * digit a 7 := by
    have hb : digit a 7 * 2 ^ 2 < radix := by omega
    rw [hvv, Nat.shiftLeft_eq]
    change digit a 7 * 2 ^ 2 % U64.size = _
    have hsize : U64.size = radix := by
      rw [U64.size, U64.numBits, UScalarTy.U64_numBits_eq]
      decide
    rw [hsize, Nat.mod_eq_of_lt hb, Nat.mul_comm]
  have hu_lt : u.val < 2 ^ 2 := by
    have := limb_lt a.val[6]!
    change digit a 6 < radix at this
    rw [huv']
    omega
  have hor : (u ||| v).val = 2 ^ 2 * digit a 7 + digit a 6 / 2 ^ 62 := by
    change (UScalar.or u v).val = _
    rw [UScalar.or, UScalar.val, BitVec.toNat_or, UScalar.bv_toNat, UScalar.bv_toNat,
      Nat.or_comm, hvv', ← Nat.two_pow_add_eq_or_of_lt hu_lt, huv']
  let lo := value (clipped a 4611686018427387903#u64)
  have heq : value a = lo + 2 ^ 446 * (u ||| v).val := by
    change value a = value (clipped a 4611686018427387903#u64) + _
    rw [ha, clip_value, hor, Nat.mul_add]
    have h6 := congrArg (fun n => radix ^ 6 * n) (Nat.mod_add_div (digit a 6) (2 ^ 62))
    change radix ^ 6 * _ = radix ^ 6 * _ at h6
    simp only [Nat.mul_add, ← Nat.mul_assoc] at h6
    omega
  have hlo : lo < 2 ^ 446 := by
    change value (clipped a 4611686018427387903#u64) < _
    rw [clip_value]
    have hlow := prefix_lt a 6
    have htop := Nat.mod_lt (digit a 6) (by decide : 0 < 2 ^ 62)
    omega
  refine ⟨u, v, hu, hv, ?_, ?_⟩
  · rw [heq, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hlo, Nat.zero_add]
  · change lo = _
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlo]

theorem rust_scalar_reduce_wide_spec (x : Std.Array Std.U64 15#usize)
    (htop : x.val[14]!.val < 2 ^ 16) :
    ∃ r, scalar.reduce_wide x = ok r ∧ ValidRust r ∧
      toNatRust r = wideToNatRust x % Curve448Math.q := by
  let n := wideToNatRust x
  let n₁ := foldNat n (radix ^ 7) fourDelta
  let n₂ := foldNat n₁ (radix ^ 7) fourDelta
  let n₃ := foldNat n₂ (2 ^ 446) delta
  have hn : n < radix ^ 7 * 2 ^ 464 := wide_lt x htop
  have hn₁ : n₁ < 2 ^ 691 :=
    (foldNat_lt n (radix ^ 7) fourDelta (2 ^ 464) (by decide) hn).trans_le (by decide)
  have hn₂ : n₂ < 2 ^ 470 :=
    (foldNat_lt n₁ (radix ^ 7) fourDelta (2 ^ 243) (by decide) hn₁).trans_le (by decide)
  have hn₃ : n₃ < 2 * order :=
    (foldNat_lt n₂ (2 ^ 446) delta (2 ^ 24) (by decide) hn₂).trans_le (by decide)
  obtain ⟨first, hf, hfv⟩ := spec_exists
    (fold_448_spec 15#usize 12#usize x (by decide) (by decide) (by decide) (by decide) rfl
      (hn₁.trans_le (by decide : 2 ^ 691 ≤ radix ^ (12#usize).val)))
  change value first = n₁ at hfv
  -- The first fold fits in eleven words. The second call reads words 7
  -- through 10 and skips word 11, which the bound forces to be zero.
  have hf_prefix : decode (digit first) 11 = value first := by
    have hfit : value first < 2 ^ 691 := hfv ▸ hn₁
    change decode (digit first) 12 < 2 ^ 691 at hfit
    rw [decode] at hfit
    change decode (digit first) 11 = decode (digit first) 12
    conv_rhs => rw [decode]
    omega
  obtain ⟨second, hs, hsv⟩ := spec_exists
    (fold_448_spec 11#usize 8#usize first (by decide) (by decide) (by decide) (by decide) hf_prefix
      (by rw [hfv]; exact hn₂.trans_le (by decide : 2 ^ 470 ≤ radix ^ (8#usize).val)))
  have hsecond : value second = n₂ := by
    change value second = foldNat (value first) (radix ^ 7) fourDelta at hsv
    simpa only [hfv] using hsv
  obtain ⟨u, hu, hru, hsh, hhigh, hlow⟩ := split_at_bit446 second (hsecond ▸ hn₂)
  let high := u ||| hu
  let low := clipped second 4611686018427387903#u64
  obtain ⟨folded, hfold, hfoldv⟩ := spec_exists (reduce_loop_spec high low)
  change value folded = (value low + high.val * delta) % radix ^ 7 at hfoldv
  have he : value folded = n₃ := by
    change value low = _ at hlow
    change high.val = _ at hhigh
    rw [hlow, hhigh, hsecond] at hfoldv
    change value folded = n₃ % radix ^ 7 at hfoldv
    rw [Nat.mod_eq_of_lt (hn₃.trans_le (by decide : 2 * order ≤ radix ^ 7))] at hfoldv
    exact hfoldv
  obtain ⟨out, hout, houtv⟩ := spec_exists (subtract_q_spec folded (he ▸ hn₃))
  have hmod : toNatRust out = n % order := by
    change value out = value folded % order at houtv
    change value out = _
    rw [houtv, he]
    change foldNat n₂ (2 ^ 446) delta % order = _
    rw [fold446_mod]
    change foldNat n₁ (radix ^ 7) fourDelta % order = _
    rw [fold448_mod]
    exact fold448_mod n
  refine ⟨out, ?_, by rw [ValidRust, hmod]; exact Nat.mod_lt _ Curve448Math.q_pos, hmod⟩
  simp +zetaHave only [scalar.reduce_wide, hf, hs, bind_ok,
    read_eq second 6#usize (by decide), read_eq second 7#usize (by decide),
    show (6#usize).val = 6 from rfl, show (7#usize).val = 7 from rfl, hru, hsh,
    lift, read_eq second 0#usize (by decide), read_eq second 1#usize (by decide),
    read_eq second 2#usize (by decide), read_eq second 3#usize (by decide),
    read_eq second 4#usize (by decide), read_eq second 5#usize (by decide), mask62_eq]
  change (do
    let f ← scalar.reduce_wide_loop high low 0#u64 0#usize
    let r ← scalar.subtract_q f
    let _ ← _root_.Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) f
    let _ ← _root_.Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) second
    let _ ← _root_.Array.Insts.ZeroizeZeroize.zeroize
      (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) first
    ok r) = ok out
  have wiped {N : Std.Usize} (a : Std.Array Std.U64 N) :
      ∃ b, _root_.Array.Insts.ZeroizeZeroize.zeroize
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) a = ok b := by
    apply _root_.Array.Insts.ZeroizeZeroize.zeroize_succeeds
    intro _
    exact ⟨0#u64, rfl⟩
  obtain ⟨_, wf⟩ := wiped folded
  obtain ⟨_, ws⟩ := wiped second
  obtain ⟨_, wfirst⟩ := wiped first
  simp only [hfold, hout, wf, ws, wfirst, bind_ok]

theorem rust_scalar_mul_spec {a b : scalar.Scalar} (_ha : ValidRust a) (_hb : ValidRust b) :
    ∃ r, scalar.Scalar.mul a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a * toNatRust b) % Curve448Math.q := by
  obtain ⟨p, hp, hpv⟩ := spec_exists
    (schoolbook_spec (N := 15#usize) 0#usize 7#usize a b (by decide) (by decide) (by decide))
  change value p = decode (fun i => digit a (0 + i)) 7 * value b at hpv
  simp only [Nat.zero_add] at hpv
  change wideToNatRust p = toNatRust a * toNatRust b at hpv
  have hp_lt : wideToNatRust p < radix ^ 14 := by
    rw [hpv, Nat.pow_add (m := 7) (n := 7)]
    exact Nat.mul_lt_mul'' (prefix_lt a 7) (prefix_lt b 7)
  have htop : p.val[14]!.val < 2 ^ 16 := by
    change decode (digit p) 15 < radix ^ 14 at hp_lt
    rw [decode] at hp_lt
    change digit p 14 < 2 ^ 16
    omega
  obtain ⟨r, hr, hv, hm⟩ := rust_scalar_reduce_wide_spec p htop
  obtain ⟨_, hw⟩ := _root_.Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨0#u64, rfl⟩) p
  exact ⟨r, by simp only [scalar.Scalar.mul, hp, hr, hw, bind_ok], hv, by rw [hm, hpv]⟩

end Curve448Core.ScalarProofs
