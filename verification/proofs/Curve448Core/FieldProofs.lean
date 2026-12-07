import Curve448Core.Funs
import Curve448Math.PrimeP

/-!
Refinement of the MIR extracted from `field.rs`. The conversion functions keep the
stored digits in Rust order. Each public specification identifies an actual successful
return from the extracted computation.
-/

open Aeneas Aeneas.Std Result ControlFlow
open Curve448Math (p p_pos)
open Curve448Math.PrimeP (F residue residue_eq res_add res_mul)
open curve448.field

-- Keep the large MIR proofs from elaborating in parallel on small machines.
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

namespace Curve448Core.FieldProofs

/-- Radix of the eight digits stored by Rust. -/
abbrev B : Nat := 0x100000000000000

def ValidRust (x : FieldElement) : Prop := ∀ i < 8, x[i]!.val < B

private def radixValue (digit : Nat → Nat) : Nat :=
  digit 0 + B * (digit 1 + B * (digit 2 + B * (digit 3 + B *
    (digit 4 + B * (digit 5 + B * (digit 6 + B * digit 7))))))

def arrayValue {ty : UScalarTy} (a : Array (UScalar ty) 8#usize) : Nat :=
  radixValue fun i => a[i]!.val

def toNatRust (x : FieldElement) : Nat := arrayValue x

def toField (x : FieldElement) : F := residue (toNatRust x)

theorem toField_val (x : FieldElement) : (toField x).val = toNatRust x % p := rfl

local macro "radix_omega" : tactic =>
  `(tactic| (simp only [B, p, Nat.reducePow, Nat.reduceAdd, Nat.reduceMul] at *; omega))

private theorem eight_bounds (f : Nat → Nat) (n : Nat) :
    (∀ i < 8, f i < n) ↔
      f 0 < n ∧ f 1 < n ∧ f 2 < n ∧ f 3 < n ∧ f 4 < n ∧ f 5 < n ∧ f 6 < n ∧ f 7 < n := by
  constructor
  · intro h
    exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
      h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)⟩
  · intro h i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

local macro "valid_bounds" h:Lean.Parser.Tactic.locationHyp : tactic =>
  `(tactic| simp only [ValidRust, eight_bounds, B, Nat.reducePow] at $h)

theorem valid_value_lt {x : FieldElement} (h : ValidRust x) : toNatRust x < B^8 := by
  valid_bounds h
  unfold toNatRust arrayValue radixValue
  radix_omega

/-! ### Checked scalar and array operations -/

theorem mask_ok : MASK56 = ok 72057594037927935#u64 := by
  unfold MASK56
  change Std.bind (ok 72057594037927936#u64) _ = _
  rw [bind_ok]
  rfl

private theorem low_digit (x : U64) :
    (x &&& 72057594037927935#u64).val = x.val % B := by
  change x.val &&& (2^56-1) = x.val % 2^56
  exact Nat.and_two_pow_sub_one_eq_mod ..

private theorem shift56 {ty : UScalarTy} (x : UScalar ty) (h : 56 < ty.numBits) :
    x >>> 56#i32 = ok (UScalar.mk (x.bv >>> (56 : Nat))) := by
  change UScalar.shiftRight_IScalar x 56#i32 = _
  unfold UScalar.shiftRight_IScalar
  simp only [show (56#i32).val ≥ 0 by decide, ite_true, UScalar.shiftRight,
    show (56#i32).toNat = 56 by decide, h]
  rfl

theorem shifted_val {ty : UScalarTy} (x : UScalar ty) (s : Nat) :
    (UScalar.mk (x.bv >>> s)).val = x.val / 2^s := by
  exact Nat.shiftRight_eq_div_pow ..

theorem rust_from_u64_spec (v : U64) :
    ∃ r, FieldElement.from_u64 v = ok r ∧ ValidRust r ∧ toNatRust r = v.val := by
  unfold FieldElement.from_u64
  simp only [mask_ok, bind_ok, lift, shift56 v (by decide)]
  refine ⟨_, rfl, ?_⟩
  have hv : v.val < 2^64 := v.bv.isLt
  simp [ValidRust, eight_bounds, toNatRust, arrayValue, radixValue, B]
  have hm : v.val &&& 72057594037927935 = v.val % 72057594037927936 := low_digit v
  have hs : (UScalar.mk (ty := .U64) (v.bv >>> (56 : Nat))).val = v.val / 72057594037927936 := shifted_val v 56
  omega

theorem modulus_ok : MODULUS = ok (Array.make 8#usize
    [72057594037927935#u64, 72057594037927935#u64, 72057594037927935#u64, 72057594037927935#u64,
     72057594037927934#u64, 72057594037927935#u64, 72057594037927935#u64, 72057594037927935#u64]) := by
  unfold MODULUS
  rw [mask_ok, bind_ok]
  change Std.bind (ok 72057594037927934#u64) _ = _
  rw [bind_ok]

theorem index_ok {α n} [Inhabited α] (a : Array α n) (i : Usize)
    (h : i.val < n.val) : Array.index_usize a i = ok a[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Array.index_usize, List.getElem?_eq_getElem hi, Array.getElem!_Nat_eq]

theorem update_ok {α n} (a : Array α n) (i : Usize) (v : α)
    (h : i.val < n.val) : Array.update a i v = ok (a.set i v) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Array.update, List.getElem?_eq_getElem hi]
  rfl

theorem read_set {α n} [Inhabited α] (a : Array α n) (i : Usize) (v : α)
    (j : Nat) (he : i.val = j) (hi : j < n.val) : (a.set i v)[j]! = v :=
  Array.getElem!_Nat_set_eq a i j v ⟨he, by simpa using hi⟩

theorem read_make {α n} [Inhabited α] (l : List α) (h : l.length = n.val) (i : Nat) :
    (Array.make n l h)[i]! = l[i]! := by simp only [Array.getElem!_Nat_eq, Array.make_val]

theorem read_repeat {α n} [Inhabited α] (v : α) (i : Nat) (h : i < n.val) :
    (Array.repeat n v)[i]! = v := by simp only [Array.getElem!_Nat_eq, Array.repeat_val, List.getElem!_replicate v h]

theorem add_ok {ty} (x y : UScalar ty) (h : x.val + y.val < 2^ty.numBits) :
    x + y = ok (UScalar.ofNatCore (x.val + y.val) h) := by
  change UScalar.tryMk _ _ = _
  simp [UScalar.tryMk, UScalar.tryMkOpt, h, Result.ofOption]

theorem mul_ok {ty} (x y : UScalar ty) (h : x.val * y.val < 2^ty.numBits) :
    x * y = ok (UScalar.ofNatCore (x.val * y.val) h) := by
  change UScalar.tryMk _ _ = _
  simp [UScalar.tryMk, UScalar.tryMkOpt, h, Result.ofOption]

theorem sub_ok {ty} (x y : UScalar ty) (h : y.val ≤ x.val) :
    x - y = ok (UScalar.ofNatCore (x.val - y.val)
      (lt_of_le_of_lt (Nat.sub_le ..) x.bv.isLt)) := by
  change UScalar.sub x y = _
  simp [UScalar.sub, Nat.not_lt.mpr h]
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le ..) x.bv.isLt)

theorem shr_ok {ty : UScalarTy} (x : UScalar ty) (h : 56 < ty.numBits) :
    x >>> 56#i32 = ok (UScalar.ofNatCore (x.val / B)
      (lt_of_le_of_lt (Nat.div_le_self ..) x.bv.isLt)) := by
  rw [shift56 x h]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  exact shifted_val x 56

theorem low_wide (x : U128) :
    (x &&& core.convert.num.FromU128U64.from 72057594037927935#u64).val = x.val % B := by
  change x.val &&& (2^56-1) = x.val % 2^56
  exact Nat.and_two_pow_sub_one_eq_mod ..

theorem next_index (x y : Usize) (h : x.val + y.val ≤ UScalar.cMax .Usize) :
    x + y = ok (Usize.ofNat (x.val + y.val) h) :=
  add_ok x y _

theorem mul_index (x y : Usize) (h : x.val * y.val ≤ UScalar.cMax .Usize) :
    x * y = ok (Usize.ofNat (x.val * y.val) h) :=
  mul_ok x y _

theorem loop_next {α β} {body : α → Result (ControlFlow α β)} {x y r}
    (h : body x = ok (cont y)) (t : loop body y = ok r) : loop body x = ok r := by
  rw [loop, h, bind_ok]
  exact t

theorem loop_last {α β} {body : α → Result (ControlFlow α β)} {x r}
    (h : body x = ok (done r)) : loop body x = ok r := by
  rw [loop, h, bind_ok]

local macro "mir_simp" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | (
    try simp only [Array.property, core.convert.num.FromU128U64.from_val_eq,
      core.convert.num.FromU128U32.from_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNat,
      shifted_val, UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq, Nat.reducePow,
      Nat.add_zero, Nat.reduceAdd, B]
    omega)) only [
    $ds,*, _root_.U64.Insts.SubtleConditionallySelectable.conditional_select, modulus_ok,
    mask_ok, index_ok, update_ok, bind_ok, lift,
    ↓read_set, read_repeat, read_make, List.getElem!_cons_zero, List.getElem!_cons_nzero,
    Nat.reduceSub, ↓Array.getElem!_Nat_set_ne,
    Array.property, mul_index, next_index, UScalar.ofNatCore_val_eq, UScalar.ofNat,
    core.convert.num.FromU128U64.from_val_eq, core.convert.num.FromU128U32.from_val_eq,
    low_wide, shifted_val, shr_ok, Nat.reduceAdd, Nat.reducePow, Nat.add_zero, Nat.zero_add,
    UScalarTy.U128_numBits_eq, UScalarTy.U64_numBits_eq, add_ok, mul_ok, sub_ok,
    ite_true, ite_false, ↓ite_eq_left, ↓ite_eq_right])

local macro "run_steps" n:num body:Lean.Parser.Tactic.simpLemma : tactic =>
  `(tactic| (
    iterate $n (apply loop_next; · mir_simp [$body] <;> rfl)
    apply loop_last
    mir_simp [$body] <;> rfl))

theorem array_ext_of_reads {T : Type} [Inhabited T] {n : Usize} {a b : Array T n}
    (h : ∀ i < n.val, a[i]! = b[i]!) : a = b := by
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [← getElem!_pos a.val i hi, ← getElem!_pos b.val i hj]
  simpa only [Array.getElem!_Nat_eq] using h i (by simpa using hi)

theorem array_write_loop_spec {T S : Type} [Inhabited T] {n : Usize}
    (body : S → Result (ControlFlow S (Array T n)))
    (state : Array T n → Usize → S) (f : Nat → T)
    (step : ∀ out i, i.val < n.val → ∃ j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state (out.set i (f i.val)) j)))
    (stop : ∀ out i, n.val ≤ i.val → body (state out i) = ok (done out))
    (out : Array T n) (i : Usize) (hi : i.val ≤ n.val)
    (prefix_eq : ∀ j < i.val, out[j]! = f j) :
    ∃ r, loop body (state out i) = ok r ∧ ∀ j < n.val, r[j]! = f j := by
  generalize hm : n.val - i.val = m
  induction m generalizing out i with
  | zero =>
    exact ⟨out, loop_last (stop out i (by omega)), fun j hj => prefix_eq j (by omega)⟩
  | succ m ih =>
    have ilt : i.val < n.val := by omega
    obtain ⟨j, hj, e⟩ := step out i ilt
    obtain ⟨r, er, hr⟩ := ih (out.set i (f i.val)) j (by omega) (by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by omega), ← eq]
      · rw [Array.getElem!_Nat_set_ne out i k _ eq]
        exact prefix_eq k (by omega)) (by omega)
    exact ⟨r, loop_next e er, hr⟩

private def selectLimb (a b : U64) (choice : U8) : U64 :=
  if choice = 1#u8 then b
  else if choice = 0#u8 then a
  else
    let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice)
    a ^^^ (mask &&& (a ^^^ b))

private theorem selectLimb_valid (a b : U64) (c : U8) (ha : a.val < B) (hb : b.val < B) :
    (selectLimb a b c).val < B := by
  unfold selectLimb
  split
  · exact hb
  split
  · exact ha
  exact Nat.xor_lt_two_pow (n := 56) ha
    (Nat.lt_of_le_of_lt Nat.and_le_right (Nat.xor_lt_two_pow (n := 56) ha hb))

theorem rust_conditional_select_spec (a b : FieldElement) (choice : U8)
    (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      ValidRust r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) := by
  let f (i : Nat) := selectLimb a[i]! b[i]! choice
  let body (s : FieldElement × FieldElement × FieldElement × Usize) :=
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      choice s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i)) f
    (fun out i hlt => by
      let j := Usize.ofNat (i.val + 1) (by
        exact Nat.le_trans (by change i.val < 8 at hlt; omega : i.val + 1 ≤ 8) (by decide))
      have next : i + 1#usize = ok j := next_index _ _ _
      have selected : _root_.U64.Insts.SubtleConditionallySelectable.conditional_select
          a[i.val]! b[i.val]! choice = ok (f i.val) := by
        simp only [_root_.U64.Insts.SubtleConditionallySelectable.conditional_select,
          f, selectLimb, beq_iff_eq]
        split <;> first | rfl | (split <;> rfl)
      exact ⟨j, rfl, by
        simp only [body, FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 8#usize from hlt, ite_true, index_ok _ i hlt, bind_ok, selected,
          update_ok out i (f i.val) hlt, next]⟩)
    (fun out i h => by
      simp only [body, FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        show ¬ i < 8#usize from Nat.not_lt.mpr h, ite_false])
    (Array.repeat 8#usize 0#u64) 0#usize (by decide)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  have digit_valid (i : Nat) (hi : i < 8) : r[i]!.val < B := by
    rw [hr i hi]
    apply selectLimb_valid
    exacts [ha i hi, hb i hi]
  refine ⟨r, by
    unfold FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      FieldElement.Insts.SubtleConditionallySelectable.conditional_select_loop
    exact (congrArg (fun x => Std.bind x ok) er).trans (bind_ok r ok),
    digit_valid, ?_, ?_⟩
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi]
    simp [f, selectLimb, h, show (0#u8 : U8) ≠ 1#u8 by decide]
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi]
    simp [f, selectLimb, h]

/-! ### Three radix carry passes -/

private def carryIn (a : Array U128 8#usize) : Nat → Nat
  | 0 => 0
  | i+1 => (a[i]!.val + carryIn a i) / B

private theorem carry_inner (a : Array U128 8#usize)
    (h : ∀ i < 8, a[i]!.val < 2^122) :
    ∃ r c, FieldElement.carry_reduce_loop0_loop0 a 0#u128 0#usize = ok (r,c) ∧
      (∀ i < 8, r[i]!.val = (a[i]!.val + carryIn a i) % B) ∧ c.val = carryIn a 8 := by
  have ht (i) (hi : i ≤ 8) : carryIn a i < 2^67 := by
    induction i with
    | zero => change 0 < 2^67; decide
    | succ i ih =>
      have ha := h i (by omega)
      have hc := ih (by omega)
      rw [carryIn]
      radix_omega
  simp only [eight_bounds, Nat.reducePow] at h
  have c1 := ht 1 (by decide)
  have c2 := ht 2 (by decide)
  have c3 := ht 3 (by decide)
  have c4 := ht 4 (by decide)
  have c5 := ht 5 (by decide)
  have c6 := ht 6 (by decide)
  have c7 := ht 7 (by decide)
  simp only [carryIn, B, Nat.reducePow, Nat.add_zero] at c1 c2 c3 c4 c5 c6 c7
  refine ⟨_, _, by unfold FieldElement.carry_reduce_loop0_loop0; run_steps 8 FieldElement.carry_reduce_loop0_loop0.body, ?_, ?_⟩
  · intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> mir_simp [carryIn, B]
  · mir_simp [carryIn, B]

private theorem carry_pass (a : Array U128 8#usize) (pass : I32)
    (h : ∀ i < 8, a[i]!.val < 2^122) (hp : pass < 3#i32) (next : I32)
    (hn : pass + 1#i32 = ok next) :
    ∃ r top, FieldElement.carry_reduce_loop0.body a pass = ok (cont (r,next)) ∧
      (∀ i < 8, r[i]!.val < 2^122) ∧
      arrayValue r + p * top = arrayValue a ∧ B^8*top ≤ arrayValue a ∧
      arrayValue r < B^8 + (1+B^4)*top ∧
      (top = 0 → ∀ i < 8, r[i]!.val < B) := by
  obtain ⟨t,c,he,hs,hc⟩ := carry_inner a h
  have hd (i : Nat) (hi : i < 8) : t[i]!.val < B := by
    rw [hs i hi]
    exact Nat.mod_lt _ (by decide)
  have hm : arrayValue t + B^8*c.val = arrayValue a := by
    unfold arrayValue radixValue
    simp (disch := decide) only [hs, hc, carryIn, Nat.add_zero]
    radix_omega
  have ht : arrayValue t < B^8 := by
    simp only [eight_bounds] at hd
    unfold arrayValue radixValue
    radix_omega
  have ha : arrayValue a < (1+B+B^2+B^3+B^4+B^5+B^6+B^7)*2^122 := by
    simp only [eight_bounds] at h
    unfold arrayValue radixValue
    radix_omega
  have cBound : c.val < 2^67 := by radix_omega
  have hb0 := hd 0 (by decide)
  have hb4 := hd 4 (by decide)
  have b0 : t[0]!.val+c.val < 2^128 := by radix_omega
  have b4 : t[4]!.val+c.val < 2^128 := by radix_omega
  let r := (t.set 0#usize (UScalar.ofNatCore _ b0)).set 4#usize (UScalar.ofNatCore _ b4)
  have reads (i : Nat) (hi : i < 8) :
      r[i]!.val = t[i]!.val + (if i = 0 ∨ i = 4 then c.val else 0) := by
    by_cases h0 : i = 0
    · subst i; mir_simp [r, eq_self, true_or]
    · by_cases h4 : i = 4
      · subst i; mir_simp [r, eq_self, or_true]
      · mir_simp [r, show (0#usize).val ≠ i from Ne.symm h0,
          show (4#usize).val ≠ i from Ne.symm h4, h0, h4, or_self, ite_false]
  have fold_value : arrayValue r = arrayValue t + (1+B^4)*c.val := by
    simp (disch := decide) only [arrayValue, radixValue, reads, ↓ite_eq_left,
      ↓ite_eq_right, Nat.add_zero]
    radix_omega
  refine ⟨r, c.val, ?_, ?_, ?_, by omega, by rw [fold_value]; exact Nat.add_lt_add_right ht _, ?_⟩
  · simp only [FieldElement.carry_reduce_loop0.body, hp, ite_true, he, bind_ok]
    change (do
      let x ← t.index_usize 0#usize
      let z ← x + c
      let t' ← t.update 0#usize z
      let y ← t'.index_usize 4#usize
      let w ← y + c
      let r ← t'.update 4#usize w
      let n ← pass + 1#i32
      ok (cont (r,n))) = _
    mir_simp [Bind.bind, hn, r]
  · intro i hi
    rw [reads i hi]
    have := hd i hi
    split <;> radix_omega
  · rw [fold_value]
    radix_omega
  · intro hz i hi
    rw [reads i hi, hz]
    simpa using hd i hi

theorem rust_carry_reduce_spec (limbs : Array U128 8#usize)
    (h : ∀ i < 8, limbs[i]!.val < 2^122) :
    ∃ r, FieldElement.carry_reduce limbs = ok r ∧ ValidRust r ∧
      toField r = residue (arrayValue limbs) := by
  obtain ⟨a, x, ea, ha, ma, xa, ba, _⟩ := carry_pass limbs 0#i32 h (by decide) 1#i32 (by rfl)
  obtain ⟨b, y, eb, hb, mb, ya, bb, _⟩ := carry_pass a 1#i32 ha (by decide) 2#i32 (by rfl)
  obtain ⟨c, z, ec, _, mc, za, _, vc⟩ := carry_pass b 2#i32 hb (by decide) 3#i32 (by rfl)
  have hlim : arrayValue limbs < (1+B+B^2+B^3+B^4+B^5+B^6+B^7)*2^122 := by
    simp only [eight_bounds] at h
    unfold arrayValue radixValue
    radix_omega
  -- The second pass has at most one top carry. If it has one, its fold is small.
  have z0 : z = 0 := by
    have hx : x < 2^67 := by radix_omega
    by_cases hy : y = 0 <;> radix_omega
  have passes : FieldElement.carry_reduce_loop0 limbs 0#i32 = ok c := by
    unfold FieldElement.carry_reduce_loop0
    exact loop_next ea (loop_next eb (loop_next ec (loop_last (by rfl))))
  have hc := vc z0
  let r : FieldElement := Array.make 8#usize
    [UScalar.cast .U64 c[0]!, UScalar.cast .U64 c[1]!, UScalar.cast .U64 c[2]!,
     UScalar.cast .U64 c[3]!, UScalar.cast .U64 c[4]!, UScalar.cast .U64 c[5]!,
     UScalar.cast .U64 c[6]!, UScalar.cast .U64 c[7]!]
  have read (i : Nat) (hi : i < 8) : r[i]!.val = c[i]!.val := by
    have cast (j : Nat) (hj : j < 8) : (UScalar.cast .U64 c[j]!).val = c[j]!.val :=
      UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (Nat.lt_trans (hc j hj) (by decide))
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      mir_simp [r] <;> apply cast <;> decide
  refine ⟨r, by mir_simp [FieldElement.carry_reduce, passes]; rfl, ?_, ?_⟩
  · intro i hi
    rw [read i hi]
    exact hc i hi
  · have mass : arrayValue c + p*(x+y+z) = arrayValue limbs := by
      rw [Nat.mul_add, Nat.mul_add]
      omega
    apply residue_eq.mpr
    have val : toNatRust r = arrayValue c := by
      simp (disch := decide) only [toNatRust, arrayValue, radixValue, read]
    rw [val, ← mass, Nat.add_mul_mod_self_left]

/-! ### Addition, subtraction, and multiplication by a word -/

theorem rust_add_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.add a b = ok r ∧ ValidRust r ∧ toField r = toField a + toField b := by
  valid_bounds ha
  valid_bounds hb
  obtain ⟨s, hs, hv, he⟩ : ∃ s,
      FieldElement.add_loop a b (Array.repeat 8#usize 0#u128) 0#usize = ok s ∧
      (∀ i < 8, s[i]!.val < 2^122) ∧ arrayValue s = toNatRust a + toNatRust b := by
    refine ⟨_, by unfold FieldElement.add_loop; run_steps 8 FieldElement.add_loop.body, ?_, ?_⟩
    · simp only [eight_bounds]
      mir_simp [B]
      omega
    · mir_simp [arrayValue, radixValue, toNatRust]
      ring
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_spec s hv
  exact ⟨r, by simp only [FieldElement.add, hs, bind_ok, hr], huv, by rw [rel, he, res_add]; rfl⟩

private def subBias (i : Nat) : Nat := if i = 4 then 2*B-4 else 2*B-2

private theorem subBias_range (i : Nat) : B ≤ subBias i ∧ subBias i < 2*B := by
  unfold subBias
  split <;> decide

private theorem radixValue_add (f g : Nat → Nat) :
    radixValue (fun i => f i + g i) = radixValue f + radixValue g := by
  unfold radixValue
  radix_omega

private theorem sub_value (a b : FieldElement) (hb : ValidRust b) :
    radixValue (fun i => a[i]!.val + subBias i - b[i]!.val) + toNatRust b =
      toNatRust a + 2*p := by
  have digit (i : Nat) (hi : i < 8) :
      a[i]!.val + subBias i - b[i]!.val + b[i]!.val = a[i]!.val + subBias i :=
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_of_lt (hb i hi))
      (Nat.le_trans (subBias_range i).1 (Nat.le_add_left ..)))
  unfold toNatRust arrayValue
  calc
    _ = radixValue (fun i => a[i]!.val + subBias i - b[i]!.val + b[i]!.val) :=
      (radixValue_add (fun i => a[i]!.val + subBias i - b[i]!.val) (fun i => b[i]!.val)).symm
    _ = radixValue (fun i => a[i]!.val + subBias i) := by
      simp (disch := decide) only [radixValue, digit]
    _ = _ := by
      rw [radixValue_add (fun i => a[i]!.val) subBias]
      rw [show radixValue subBias = 2*p by decide]

private theorem sub_step (a b md : FieldElement) (out : Array U128 8#usize)
    (i j : Usize) (hi : i.val < 8) (m sum mag : U64) (word : U128)
    (em : MODULUS = ok md) (mul : 2#u64 * md[i.val]! = ok m)
    (add : a[i.val]! + m = ok sum) (sub : sum - b[i.val]! = ok mag)
    (wide : core.convert.num.FromU128U64.from mag = word) (next : i + 1#usize = ok j) :
    FieldElement.sub_loop.body a b out i = ok (cont (a, b, out.set i word, j)) := by
  simp only [FieldElement.sub_loop.body, show i < 8#usize from hi, ite_true,
    index_ok a i hi, em, bind_ok, index_ok md i hi, mul, add, index_ok b i hi, sub, wide,
    lift, update_ok out i word hi, next]

private def subWord (a b : FieldElement) (i : Nat) : U128 :=
  UScalar.ofNatCore (a[i]!.val + subBias i - b[i]!.val) (by
    have hb := (subBias_range i).2
    have ha := a[i]!.bv.isLt
    change a[i]!.val < 2^64 at ha
    change _ < 2^128
    exact lt_of_le_of_lt (Nat.sub_le ..) (by radix_omega))

private theorem subWord_val (a b : FieldElement) (i : Nat) :
    (subWord a b i).val = a[i]!.val + subBias i - b[i]!.val := rfl

private theorem sub_words (x y m : U64) (bias : Nat)
    (hx : x.val < B) (hy : y.val < B)
    (hm : 2*m.val = bias) (lo : B ≤ bias) (up : bias < 2*B) :
    ∃ twice sum diff : U64, 2#u64 * m = ok twice ∧ x + twice = ok sum ∧
      sum - y = ok diff ∧ diff.val = x.val + bias - y.val := by
  have hm' : (2#u64).val * m.val < 2^64 := by
    change 2*m.val < 2^64
    rw [hm]
    radix_omega
  let twice : U64 := UScalar.ofNatCore _ hm'
  have vt : twice.val = bias := hm
  have hs : x.val + twice.val < 2^64 := by rw [vt]; radix_omega
  let sum : U64 := UScalar.ofNatCore _ hs
  have vs : sum.val = x.val + bias := congrArg (x.val + ·) vt
  have hd : y.val ≤ sum.val := by rw [vs]; omega
  refine ⟨twice, sum, _, mul_ok _ _ hm', add_ok _ _ hs, sub_ok _ _ hd, ?_⟩
  change sum.val - y.val = _
  rw [vs]

private abbrev radixMask := 72057594037927935#u64

abbrev modulusDigits : Array U64 8#usize := Array.make 8#usize
  [radixMask, radixMask, radixMask, radixMask, 72057594037927934#u64, radixMask, radixMask, radixMask]

private theorem subBias_eq (i : Nat) (hi : i < 8) :
    2*modulusDigits[i]!.val = subBias i := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem sub_step_values (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b)
    (out : Array U128 8#usize) (i : Usize) (hi : i.val < 8) :
    ∃ j : Usize, j.val = i.val + 1 ∧
      FieldElement.sub_loop.body a b out i =
        ok (cont (a, b, out.set i (subWord a b i.val), j)) := by
  obtain ⟨lo, up⟩ := subBias_range i.val
  obtain ⟨twice, sum, diff, mul, add, sub, val⟩ :=
    sub_words a[i.val]! b[i.val]! modulusDigits[i.val]! (subBias i.val)
      (ha i.val hi) (hb i.val hi) (subBias_eq i.val hi) lo up
  have cast : core.convert.num.FromU128U64.from diff = subWord a b i.val := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromU128U64.from_val_eq, subWord_val]
    exact val
  have bound : i.val + 1 ≤ UScalar.cMax .Usize :=
    Nat.le_trans (by omega : i.val+1 ≤ 8) (by decide)
  let j := Usize.ofNat (i.val+1) bound
  have next : i + 1#usize = ok j := next_index _ _ bound
  exact ⟨j, rfl, sub_step a b modulusDigits out i j hi twice sum diff (subWord a b i.val)
    modulus_ok mul add sub cast next⟩

private theorem sub_loop_values (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.sub_loop a b (Array.repeat 8#usize 0#u128) 0#usize = ok r ∧
      ∀ i < 8, r[i]! = subWord a b i := by
  let body : FieldElement × FieldElement × Array U128 8#usize × Usize →
      Result (ControlFlow (FieldElement × FieldElement × Array U128 8#usize × Usize)
        (Array U128 8#usize)) :=
    fun (a, b, out, i) => FieldElement.sub_loop.body a b out i
  obtain ⟨r, er, read⟩ := array_write_loop_spec body (fun out i => (a, b, out, i)) (subWord a b)
    (sub_step_values a b ha hb)
    (fun out i h => by
      simp only [body, FieldElement.sub_loop.body, show ¬ i < 8#usize from Nat.not_lt.mpr h, ite_false])
    (Array.repeat 8#usize 0#u128) 0#usize (by decide) (fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨r, ?_, read⟩
  change loop body (a, b, Array.repeat 8#usize 0#u128, 0#usize) = ok r
  exact er

private theorem subWord_bound (a b : FieldElement) (i : Nat) (ha : a[i]!.val < B) :
    (subWord a b i).val < 2^122 := by
  rw [subWord_val]
  have bias := (subBias_range i).2
  exact lt_of_le_of_lt (Nat.sub_le ..) (by radix_omega)

private theorem sub_array_value (a b : FieldElement) (s : Array U128 8#usize)
    (hb : ValidRust b) (read : ∀ i < 8, s[i]! = subWord a b i) :
    arrayValue s + toNatRust b = toNatRust a + 2*p := by
  have eq : arrayValue s = radixValue (fun i => a[i]!.val + subBias i - b[i]!.val) := by
    simp (disch := decide) only [arrayValue, radixValue, read, subWord_val]
  rw [eq]
  exact sub_value a b hb

private theorem residue_sub_of_mass (out a b : Nat) (mass : out + b = a + 2*p) :
    residue out = residue a - residue b := by
  have eq : residue out + residue b = residue a := by
    rw [← res_add, mass]
    exact residue_eq.mpr (by rw [Nat.add_mul_mod_self_right])
  exact (Lean.Grind.AddCommGroup.sub_eq_iff.mpr eq.symm).symm

theorem rust_sub_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.sub a b = ok r ∧ ValidRust r ∧ toField r = toField a - toField b := by
  obtain ⟨s, hs, read⟩ := sub_loop_values a b ha hb
  have hv (i : Nat) (hi : i < 8) : s[i]!.val < 2^122 := by
    rw [read i hi]
    exact subWord_bound a b i (ha i hi)
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_spec s hv
  have out := residue_sub_of_mass _ _ _ (sub_array_value a b s hb read)
  exact ⟨r, by simp only [FieldElement.sub, hs, bind_ok, hr], huv, rel.trans out⟩

theorem rust_mul_small_spec (a : FieldElement) (ha : ValidRust a) (k : U32) :
    ∃ r, FieldElement.mul_small a k = ok r ∧ ValidRust r ∧
      toField r = toField a * residue k.val := by
  have hk : k.val < 2^32 := k.bv.isLt
  have product_bound (i : Nat) (hi : i < 8) : a[i]!.val*k.val < 2^122 :=
    lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt (ha i hi)) (Nat.le_of_lt hk)) (by decide)
  have hp0 := product_bound 0 (by decide)
  have hp1 := product_bound 1 (by decide)
  have hp2 := product_bound 2 (by decide)
  have hp3 := product_bound 3 (by decide)
  have hp4 := product_bound 4 (by decide)
  have hp5 := product_bound 5 (by decide)
  have hp6 := product_bound 6 (by decide)
  have hp7 := product_bound 7 (by decide)
  have products := (eight_bounds (fun i => a[i]!.val*k.val) (2^122)).mp product_bound
  simp only [Nat.reducePow] at products
  obtain ⟨s, hs, hv, he⟩ : ∃ s,
      FieldElement.mul_small_loop a k (Array.repeat 8#usize 0#u128) 0#usize = ok s ∧
      (∀ i < 8, s[i]!.val < 2^122) ∧ arrayValue s = toNatRust a * k.val := by
    refine ⟨_, by unfold FieldElement.mul_small_loop; run_steps 8 FieldElement.mul_small_loop.body, ?_, ?_⟩
    · simp only [eight_bounds]
      mir_simp [B]
      exact products
    · mir_simp [arrayValue, radixValue, toNatRust]
      ring
  obtain ⟨r, hr, huv, rel⟩ := rust_carry_reduce_spec s hv
  exact ⟨r, by simp only [FieldElement.mul_small, hs, bind_ok, hr], huv, by rw [rel, he, res_mul]; rfl⟩

theorem rust_zero_valid : ValidRust FieldElement.ZERO := by
  intro i hi
  simpa only [FieldElement.ZERO, read_repeat (n := 8#usize) _ i hi] using (show (0#u64).val < B by decide)

theorem rust_zero_nat : toNatRust FieldElement.ZERO = 0 := by
  simp (disch := decide) only [FieldElement.ZERO, toNatRust, arrayValue, radixValue,
    read_repeat]
  rfl

theorem rust_zero_field : toField FieldElement.ZERO = 0 := by
  rw [toField, rust_zero_nat]
  rfl

theorem toNatRust_parity (a : FieldElement) : toNatRust a % 2 = a[0]!.val % 2 := by
  unfold toNatRust arrayValue radixValue
  radix_omega

theorem rust_neg_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.neg a = ok r ∧ ValidRust r ∧ toField r = -toField a := by
  obtain ⟨r, hr, hv, he⟩ := rust_sub_spec FieldElement.ZERO a rust_zero_valid ha
  exact ⟨r, hr, hv, by
    rw [he, rust_zero_field, Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.zero_add]⟩

/-! ### Trial subtraction and canonical selection -/

/-- One radix subtraction. The high bit of the wrapped difference is its borrow. -/
private theorem subtract_digit (x m b : U64) (hx : x.val < B) (hm : m.val < B) (hb : b.val ≤ 1) :
    ∃ s w d c : U64, m + b = ok s ∧ core.num.U64.wrapping_sub x s = w ∧
      w >>> 63#i32 = ok c ∧ w &&& radixMask = d ∧
      d.val < B ∧ c.val ≤ 1 ∧ d.val + m.val + b.val = x.val + B*c.val := by
  have bound : m.val + b.val < 2^64 := by unfold B at hm; omega
  let s := UScalar.ofNatCore (ty := .U64) (m.val+b.val) bound
  let w := core.num.U64.wrapping_sub x s
  let c : U64 := ⟨w.bv >>> (63 : Nat)⟩
  refine ⟨s,w,_,c,add_ok m b _,rfl,?_,rfl,?_⟩
  · rfl
  have hs : s.val = m.val+b.val := rfl
  have hw : w.val = (x.val + (2^64 - s.val)) % 2^64 :=
    by simpa only [w, UScalar.size_def, UScalarTy.U64_numBits_eq] using core.num.U64.wrapping_sub_val_eq x s
  have hc : c.val = w.val / 2^63 := shifted_val w 63
  rw [low_digit]
  simp only [B, Nat.reducePow] at *
  by_cases h : x.val < m.val+b.val <;> omega

theorem subtract_iteration (a : FieldElement) (out : Array U64 8#usize) (i j : Usize)
    (b : U64) (hi : i.val < 8) (hn : i + 1#usize = ok j)
    (hx : a[i.val]!.val < B) (hm : modulusDigits[i.val]!.val < B) (hb : b.val ≤ 1) :
    ∃ d c : U64, FieldElement.subtract_modulus_loop.body a b out i = ok (cont (a,c,out.set i d,j)) ∧
      d.val < B ∧ c.val ≤ 1 ∧ d.val + modulusDigits[i.val]!.val + b.val = a[i.val]!.val + B*c.val := by
  obtain ⟨s,w,d,c,es,ew,ec,ed,hs⟩ := subtract_digit _ _ _ hx hm hb
  refine ⟨d,c,?_,hs⟩
  have ilt : i < 8#usize := hi
  have hm' : MODULUS = ok modulusDigits := modulus_ok
  simp only [FieldElement.subtract_modulus_loop.body, ilt, ite_true, hm', index_ok a i hi, index_ok modulusDigits i hi,
    bind_ok, es, ew, lift, ec, mask_ok, ed, update_ok out i d hi, hn]

theorem subtract_modulus_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ d c, FieldElement.subtract_modulus a = ok (d, c) ∧ ValidRust d ∧
      (c = 1#u8 ↔ toNatRust a < p) ∧ (c = 0#u8 ∨ c = 1#u8) ∧
      toNatRust d + p = toNatRust a + B^8*c.val := by
  have bound := valid_value_lt ha
  let t0 := Array.repeat 8#usize 0#u64
  let c0 := 0#u64
  obtain ⟨d0,c1,e0,hd0,hc1,v0⟩ := subtract_iteration a t0 0#usize 1#usize c0
    (by decide) (next_index _ _ (by decide)) (ha 0 (by decide)) (by mir_simp [modulusDigits]; decide) (by decide)
  let t1 := t0.set 0#usize d0
  obtain ⟨d1,c2,e1,hd1,hc2,v1⟩ := subtract_iteration a t1 1#usize 2#usize c1
    (by decide) (next_index _ _ (by decide)) (ha 1 (by decide)) (by mir_simp [modulusDigits]; decide) hc1
  let t2 := t1.set 1#usize d1
  obtain ⟨d2,c3,e2,hd2,hc3,v2⟩ := subtract_iteration a t2 2#usize 3#usize c2
    (by decide) (next_index _ _ (by decide)) (ha 2 (by decide)) (by mir_simp [modulusDigits]; decide) hc2
  let t3 := t2.set 2#usize d2
  obtain ⟨d3,c4,e3,hd3,hc4,v3⟩ := subtract_iteration a t3 3#usize 4#usize c3
    (by decide) (next_index _ _ (by decide)) (ha 3 (by decide)) (by mir_simp [modulusDigits]; decide) hc3
  let t4 := t3.set 3#usize d3
  obtain ⟨d4,c5,e4,hd4,hc5,v4⟩ := subtract_iteration a t4 4#usize 5#usize c4
    (by decide) (next_index _ _ (by decide)) (ha 4 (by decide)) (by mir_simp [modulusDigits]; decide) hc4
  let t5 := t4.set 4#usize d4
  obtain ⟨d5,c6,e5,hd5,hc6,v5⟩ := subtract_iteration a t5 5#usize 6#usize c5
    (by decide) (next_index _ _ (by decide)) (ha 5 (by decide)) (by mir_simp [modulusDigits]; decide) hc5
  let t6 := t5.set 5#usize d5
  obtain ⟨d6,c7,e6,hd6,hc7,v6⟩ := subtract_iteration a t6 6#usize 7#usize c6
    (by decide) (next_index _ _ (by decide)) (ha 6 (by decide)) (by mir_simp [modulusDigits]; decide) hc6
  let t7 := t6.set 6#usize d6
  obtain ⟨d7,c8,e7,hd7,hc8,v7⟩ := subtract_iteration a t7 7#usize 8#usize c7
    (by decide) (next_index _ _ (by decide)) (ha 7 (by decide)) (by mir_simp [modulusDigits]; decide) hc7
  let t8 := t7.set 7#usize d7
  have trial : FieldElement.subtract_modulus_loop a 0#u64 t0 0#usize = ok (c8,t8) := by
    unfold FieldElement.subtract_modulus_loop
    apply loop_next e0
    apply loop_next e1
    apply loop_next e2
    apply loop_next e3
    apply loop_next e4
    apply loop_next e5
    apply loop_next e6
    apply loop_next e7
    apply loop_last
    rfl
  have reads : ∀ i < 8, t8[i]!.val = ([d0,d1,d2,d3,d4,d5,d6,d7] : List U64)[i]!.val := by
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      mir_simp [t8, t7, t6, t5, t4, t3, t2, t1]
  have hv : ValidRust t8 := by
    valid_bounds ⊢
    simp (disch := decide) only [reads, List.getElem!_cons_zero, List.getElem!_cons_nzero, Nat.reduceSub]
    exact ⟨hd0,hd1,hd2,hd3,hd4,hd5,hd6,hd7⟩
  have hval := valid_value_lt hv
  have mass : toNatRust t8 + p = toNatRust a + B^8*c8.val := by
    simp (disch := decide) only [toNatRust, arrayValue, radixValue, reads, List.getElem!_cons_zero,
      List.getElem!_cons_nzero, Nat.reduceSub, p, B, Nat.reducePow]
    change d0.val + 72057594037927935 + 0 = a[0]!.val + 72057594037927936*c1.val at v0
    change d1.val + 72057594037927935 + c1.val = a[1]!.val + 72057594037927936*c2.val at v1
    change d2.val + 72057594037927935 + c2.val = a[2]!.val + 72057594037927936*c3.val at v2
    change d3.val + 72057594037927935 + c3.val = a[3]!.val + 72057594037927936*c4.val at v3
    change d4.val + 72057594037927934 + c4.val = a[4]!.val + 72057594037927936*c5.val at v4
    change d5.val + 72057594037927935 + c5.val = a[5]!.val + 72057594037927936*c6.val at v5
    change d6.val + 72057594037927935 + c6.val = a[6]!.val + 72057594037927936*c7.val at v6
    change d7.val + 72057594037927935 + c7.val = a[7]!.val + 72057594037927936*c8.val at v7
    omega
  let choice := UScalar.cast .U8 c8
  have call : FieldElement.subtract_modulus a = ok (t8,choice) := by
    simp only [FieldElement.subtract_modulus, trial, lift, bind_ok,
      subtle.Choice.Insts.CoreConvertFromU8.from, t0]; rfl
  have cp : choice.val = c8.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by change c8.val < 256; omega)
  have choice_valid : choice = 0#u8 ∨ choice = 1#u8 := by
    have h : choice.val = 0 ∨ choice.val = 1 := by omega
    exact h.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  have iff_one : choice = 1#u8 ↔ c8.val = 1 :=
    ⟨fun e => cp.symm.trans (congrArg UScalar.val e), fun e => UScalar.eq_of_val_eq (cp.trans e)⟩
  refine ⟨t8, choice, call, hv, ?_, choice_valid, by rw [cp]; exact mass⟩
  rw [iff_one]
  radix_omega

theorem rust_canonical_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.canonical a = ok r ∧ ValidRust r ∧ toNatRust r < p ∧
      toNatRust r = toNatRust a % p := by
  obtain ⟨d, c, ed, hd, hc, hbit, hm⟩ := subtract_modulus_spec a ha
  obtain ⟨r, er, hr, e0, e1⟩ := rust_conditional_select_spec d a c hd ha
  have bound := valid_value_lt ha
  refine ⟨r, by simp only [FieldElement.canonical, ed, bind_ok]; exact er, hr, ?_⟩
  rcases hbit with z | o
  · rw [e0 z]
    have cv : c.val = 0 := congrArg UScalar.val z
    rw [cv, Nat.mul_zero, Nat.add_zero] at hm
    have hlt : toNatRust d < p := by radix_omega
    exact ⟨hlt, by rw [← hm, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]⟩
  · rw [e1 o]
    exact ⟨hc.mp o, (Nat.mod_eq_of_lt (hc.mp o)).symm⟩

/-- The radix interpretation is injective on arrays of valid digits. -/
theorem canonical_digits {a b : FieldElement} (ha : ValidRust a) (hb : ValidRust b)
    (h : toNatRust a = toNatRust b) : a = b := by
  have peel {x y u v : Nat} (hx : x < B) (hy : y < B)
      (e : x + B*u = y + B*v) : x = y ∧ u = v := by
    have lo := congrArg (· % B) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at lo
    exact ⟨lo, by unfold B at e; omega⟩
  unfold toNatRust arrayValue radixValue at h
  obtain ⟨h0,h⟩ := peel (ha 0 (by decide)) (hb 0 (by decide)) h
  obtain ⟨h1,h⟩ := peel (ha 1 (by decide)) (hb 1 (by decide)) h
  obtain ⟨h2,h⟩ := peel (ha 2 (by decide)) (hb 2 (by decide)) h
  obtain ⟨h3,h⟩ := peel (ha 3 (by decide)) (hb 3 (by decide)) h
  obtain ⟨h4,h⟩ := peel (ha 4 (by decide)) (hb 4 (by decide)) h
  obtain ⟨h5,h⟩ := peel (ha 5 (by decide)) (hb 5 (by decide)) h
  obtain ⟨h6,h⟩ := peel (ha 6 (by decide)) (hb 6 (by decide)) h
  have h7 : a[7]!.val = b[7]!.val := h
  apply array_ext_of_reads
  intro i hi
  change i < 8 at hi
  apply UScalar.eq_of_val_eq
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-! ### Canonical little-endian encoding -/


/-! ### Little-endian wire arrays -/

/-- Interpret the first `n` digits of a little-endian sequence. -/
def leDigits (base : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, digit => digit 0 + base * leDigits base n (fun i => digit (i+1))

theorem leDigits_congr (base n : Nat) {f g : Nat → Nat} (h : ∀ i < n, f i = g i) :
    leDigits base n f = leDigits base n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [leDigits, leDigits, h 0 (by omega), ih (fun i hi => h (i+1) (by omega))]

theorem leDigits_append (base m n : Nat) (f : Nat → Nat) :
    leDigits base (m+n) f =
      leDigits base m f + base^m * leDigits base n (fun i => f (m+i)) := by
  induction m generalizing f with
  | zero => simp [leDigits]
  | succ m ih =>
    rw [Nat.succ_add, leDigits, leDigits, ih, Nat.mul_add, Nat.pow_succ, Nat.add_assoc,
      Nat.mul_left_comm base, ← Nat.mul_assoc]
    rw [leDigits_congr base n (fun i _ => by rw [Nat.add_right_comm])]

theorem leDigits_lt (base n : Nat) (f : Nat → Nat) (_hb : 0 < base)
    (h : ∀ i < n, f i < base) : leDigits base n f < base^n := by
  induction n generalizing f with
  | zero => change 0 < 1; decide
  | succ n ih =>
    have h0 := h 0 (by omega)
    have ht := ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))
    have lem := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
    rw [Nat.mul_succ] at lem
    rw [Nat.pow_succ, Nat.mul_comm (base^n) base, leDigits]
    omega

private theorem leDigits_encode (base n x : Nat) (hb : 0 < base) (hx : x < base^n) :
    leDigits base n (fun j => x / base^j % base) = x := by
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp hx).symm
  | succ n ih =>
    have hd : x / base < base^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.pow_succ] using hx)
    have shift (i : Nat) : x / base^(i+1) % base = (x / base) / base^i % base := by
      rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
    simp only [leDigits, Nat.pow_zero, Nat.div_one, shift, ih _ hd, Nat.mod_add_div]

def toByteVector (bs : Array U8 56#usize) : Vector UInt8 56 :=
  Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩

theorem vector_byte (bs : Array U8 56#usize) (i : Nat) (hi : i < 56) :
    (toByteVector bs)[i] = ⟨bs[i]!.bv⟩ := by simp only [toByteVector, Vector.getElem_ofFn]

/-- The integer encoded by Rust's 56-byte little-endian array. -/
def bytesToNat (bs : Array U8 56#usize) : Nat := leDigits 256 56 fun i => bs[i]!.val

private theorem list_ofFn_leDigits (n : Nat) (f : Nat → UInt8) :
    Curve448Math.leBytesList (List.ofFn (fun i : Fin n => f i.val)) =
      leDigits 256 n (fun i => (f i).toNat) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ, Curve448Math.leBytesList, leDigits, ← ih]
    rfl

theorem leBytes_toByteVector (bs : Array U8 56#usize) :
    Curve448Math.leBytes (toByteVector bs) = bytesToNat bs := by
  simpa only [Curve448Math.leBytes, toByteVector, Vector.toList_ofFn, bytesToNat, UInt8.toNat, UScalar.val] using
    list_ofFn_leDigits 56 (fun i => (⟨bs[i]!.bv⟩ : UInt8))

private theorem byte_groups (f : Nat → Nat) :
    leDigits 256 56 f = radixValue (fun i => leDigits 256 7 (fun j => f (7*i+j))) := by
  unfold radixValue
  rw [show (56 : Nat) = 7 + 49 by decide, leDigits_append,
    show (49 : Nat) = 7 + 42 by decide, leDigits_append,
    show (42 : Nat) = 7 + 35 by decide, leDigits_append,
    show (35 : Nat) = 7 + 28 by decide, leDigits_append,
    show (28 : Nat) = 7 + 21 by decide, leDigits_append,
    show (21 : Nat) = 7 + 14 by decide, leDigits_append,
    show (14 : Nat) = 7 + 7 by decide, leDigits_append]
  rfl

private theorem bytes_of_digits (a : FieldElement) (bs : Array U8 56#usize)
    (h : ∀ i < 8, leDigits 256 7 (fun j => bs[7*i+j]!.val) = a[i]!.val) :
    bytesToNat bs = toNatRust a := by
  simp (disch := decide) only [bytesToNat, byte_groups, toNatRust, arrayValue, radixValue, h]

private theorem decode_cons (b : BitVec 8) (bs : List (BitVec 8)) :
    (BitVec.fromLEBytes (b :: bs)).toNat = b.toNat + 256*(BitVec.fromLEBytes bs).toNat := by
  rw [BitVec.fromLEBytes]
  simp only [List.length_cons, Nat.mul_succ, BitVec.toNat_or, ← BitVec.shiftLeftZeroExtend_eq,
    BitVec.toNat_shiftLeftZeroExtend, Nat.shiftLeft_eq]
  rw [BitVec.toNat_setWidth_of_le (by omega)]
  change b.toNat ||| ((BitVec.fromLEBytes bs).toNat * 256) = _
  rw [Nat.or_comm, Nat.mul_comm _ 256]
  exact (Nat.two_pow_add_eq_or_of_lt b.isLt _).symm.trans (Nat.add_comm ..)

private theorem decode_word (a b c d e f g : U8) :
    (core.num.U64.from_le_bytes (Array.make 8#usize [a,b,c,d,e,f,g,0#u8])).val =
    a.val + 256*(b.val + 256*(c.val + 256*(d.val + 256*(e.val + 256*(f.val + 256*g.val))))) := by
  change (BitVec.fromLEBytes ((Array.make 8#usize [a,b,c,d,e,f,g,0#u8]).val.map U8.bv)).toNat = _
  rw [Array.make_val]
  change (BitVec.fromLEBytes [a.bv,b.bv,c.bv,d.bv,e.bv,f.bv,g.bv,(0#u8).bv]).toNat = _
  simp only [decode_cons]
  simp only [show (BitVec.fromLEBytes []).toNat = 0 by rfl, show (0#u8).bv.toNat = 0 by rfl,
    Nat.mul_zero, Nat.add_zero]
  rfl

theorem rust_from_bytes_mod_p_spec (bs : Array U8 56#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs := by
  obtain ⟨r, hr, h⟩ : ∃ r,
      FieldElement.from_bytes_mod_p_loop bs (Array.repeat 8#usize 0#u64) 0#usize = ok r ∧
      ∀ i < 8, r[i]!.val = leDigits 256 7 (fun j => bs[7*i+j]!.val) := by
    refine ⟨_, by unfold FieldElement.from_bytes_mod_p_loop; run_steps 8 FieldElement.from_bytes_mod_p_loop.body, ?_⟩
    intro i hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      mir_simp [decode_word] <;> rfl
  refine ⟨r, by simp only [FieldElement.from_bytes_mod_p, hr, bind_ok], ?_,
    (bytes_of_digits r bs (fun i hi => (h i hi).symm)).symm⟩
  intro i hi
  rw [h i hi]
  exact leDigits_lt 256 7 _ (by decide) (fun j _ => bs[7*i+j]!.bv.isLt)

private theorem byte_of_word (x : U64) (j : Fin 7) :
    ((core.num.U64.to_le_bytes x)[j.val]!).val = x.val / 256^j.val % 256 := by
  have hj : j.val < x.bv.toLEBytes.length := by
    rw [BitVec.toLEBytes_length]
    exact lt_trans j.isLt (by decide)
  simp only [core.num.U64.to_le_bytes, Array.getElem!_Nat_eq, Array.from_val,
    List.getElem!_map_eq _ _ _ hj, UScalar.val]
  apply Nat.eq_of_testBit_eq
  intro i
  change (x.bv.toLEBytes[j.val]!).testBit i = (x.bv.toNat / (2^8)^j.val % 2^8).testBit i
  rw [← pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases hi : i < 8
  · rw [BitVec.toLEBytes_getElem!_testBit _ _ _ hi, BitVec.getElem!_eq_testBit_toNat]
    simp only [hi, decide_true, Bool.true_and, Nat.add_comm]
  · simp only [hi, decide_false, Bool.false_and]
    exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (x.bv.toLEBytes[j.val]!).isLt
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))

private theorem byte_at (x : U64) (j : Nat) (hj : j < 7) :
    ((core.num.U64.to_le_bytes x)[j]!).val = x.val / 256^j % 256 :=
  byte_of_word x ⟨j,hj⟩

private abbrev Wire := Array U8 56#usize

/-- The first `n` seven-byte groups have already been written in little-endian order. -/
private def encodedPrefix (a : FieldElement) (bs : Wire) (n : Nat) : Prop :=
  ∀ i j : Nat, i < n → j < 7 → bs[7*i+j]!.val = a[i]!.val / 256^j % 256

private theorem encode_step (a : FieldElement) (bs : Wire) (i : Usize)
    (hi : i.val < 8) (pre : encodedPrefix a bs i.val) :
    ∃ bs', FieldElement.to_bytes_loop.body a bs i = ok (cont (bs', Usize.ofNat (i.val+1)
      (by change _ ≤ 4294967295; omega))) ∧ encodedPrefix a bs' (i.val+1) := by
  have ilt : i < 8#usize := hi
  have maxSize : UScalar.cMax .Usize = 4294967295 := rfl
  refine ⟨_, by mir_simp [FieldElement.to_bytes_loop.body, ilt, maxSize]; rfl, ?_⟩
  intro u j hu hj
  by_cases h : u = i.val
  · subst u
    have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases cases with h|h|h|h|h|h|h <;> subst j <;> mir_simp [byte_at]
    all_goals rw [read_set] <;> first | rfl | (change _ < 56; omega) | exact byte_at _ _ (by decide)
  · have hu' : u < i.val := by omega
    convert pre u j hu' hj using 1
    mir_simp [maxSize]

private theorem encode_loop (a : FieldElement) (bs : Wire) (i : Usize)
    (hi : i.val ≤ 8) (pre : encodedPrefix a bs i.val) :
    ∃ r, FieldElement.to_bytes_loop a bs i = ok r ∧ encodedPrefix a r 8 := by
  by_cases lt : i.val < 8
  · obtain ⟨bs',step,spec⟩ := encode_step a bs i lt pre
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have hj : j.val = i.val+1 := rfl
    obtain ⟨r,hr,he⟩ := encode_loop a bs' j (by omega) (by simpa only [hj] using spec)
    refine ⟨r, ?_, he⟩
    unfold FieldElement.to_bytes_loop at hr ⊢
    exact loop_next (x := (bs,i)) (y := (bs',j)) step hr
  · have he : i.val = 8 := by omega
    refine ⟨bs, ?_, he ▸ pre⟩
    unfold FieldElement.to_bytes_loop
    apply loop_last
    simp only [FieldElement.to_bytes_loop.body, show ¬i < 8#usize from lt, ite_false]
termination_by 8-i.val
decreasing_by change 8-(i.val+1) < 8-i.val; omega

theorem rust_to_bytes_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ bytesToNat bs = (toField a).val := by
  obtain ⟨fe, hfe, hv, _, hn⟩ := rust_canonical_spec a ha
  obtain ⟨bs, hr, hs⟩ := encode_loop fe (Array.repeat 56#usize 0#u8) 0#usize (by decide)
    (by intro i j hi; exact (Nat.not_lt_zero i hi).elim)
  refine ⟨bs, by simp only [FieldElement.to_bytes, hfe, bind_ok, hr], ?_⟩
  rw [bytes_of_digits fe bs (fun i hi => ?_), hn, toField_val]
  rw [leDigits_congr 256 7 (fun j hj => hs i j hi hj)]
  exact leDigits_encode 256 7 _ (by decide) (hv i hi)

/-! ### Four-by-four products and Karatsuba recombination -/

private abbrev Quad := Array U64 4#usize
private abbrev Seven := Array U128 7#usize

private def convolution (a b : Quad) (i : Fin 7) : Nat :=
  match i.val with
  | 0 => a[0]!.val*b[0]!.val
  | 1 => a[0]!.val*b[1]!.val + a[1]!.val*b[0]!.val
  | 2 => a[0]!.val*b[2]!.val + a[1]!.val*b[1]!.val + a[2]!.val*b[0]!.val
  | 3 => a[0]!.val*b[3]!.val + a[1]!.val*b[2]!.val + a[2]!.val*b[1]!.val + a[3]!.val*b[0]!.val
  | 4 => a[1]!.val*b[3]!.val + a[2]!.val*b[2]!.val + a[3]!.val*b[1]!.val
  | 5 => a[2]!.val*b[3]!.val + a[3]!.val*b[2]!.val
  | _ => a[3]!.val*b[3]!.val

private def eval4 (a : Quad) : Nat :=
  a[0]!.val + B * (a[1]!.val + B * (a[2]!.val + B * a[3]!.val))

private def eval7 (c : Fin 7 → Nat) : Nat :=
  c ⟨0, by decide⟩ + B * (c ⟨1, by decide⟩ + B * (c ⟨2, by decide⟩ + B *
    (c ⟨3, by decide⟩ + B * (c ⟨4, by decide⟩ + B * (c ⟨5, by decide⟩ + B * c ⟨6, by decide⟩)))))

private theorem convolution_value (a b : Quad) :
    eval7 (convolution a b) = eval4 a * eval4 b := by
  simp only [eval7, convolution, eval4]
  ring

private abbrev read7 (a : Seven) (i : Fin 7) : Nat := a[i.val]!.val

private def quadBound (a : Quad) : Prop := ∀ i : Fin 4, a[i.val]!.val < 2*B

private theorem row_next {a b : Quad} {p q : Seven} {i j : Usize}
    (hi : i < 4#usize) (hn : i + 1#usize = ok j)
    (row : FieldElement.mul_four_loop0_loop0 a b p i 0#usize = ok q) :
    FieldElement.mul_four_loop0.body a b p i = ok (cont (q,j)) := by
  simp only [FieldElement.mul_four_loop0.body, hi, ite_true, row, bind_ok, hn]

private theorem mul_four_spec (a b : Quad) (ha : quadBound a) (hb : quadBound b) :
    ∃ r, FieldElement.mul_four a b = ok r ∧ read7 r = convolution a b ∧
      ∀ i : Fin 7, read7 r i < 2^117 := by
  -- Each half-sum is below 2^57, including in the third Karatsuba product.
  have term (i j : Fin 4) : a[i.val]!.val*b[j.val]!.val ≤ 2^114 :=
    show _ ≤ (2*B)*(2*B) from Nat.mul_le_mul (Nat.le_of_lt (ha i)) (Nat.le_of_lt (hb j))
  have h00 : a[0]!.val*b[0]!.val ≤ 2^114 := term 0 0
  have h01 : a[0]!.val*b[1]!.val ≤ 2^114 := term 0 1
  have h02 : a[0]!.val*b[2]!.val ≤ 2^114 := term 0 2
  have h03 : a[0]!.val*b[3]!.val ≤ 2^114 := term 0 3
  have h10 : a[1]!.val*b[0]!.val ≤ 2^114 := term 1 0
  have h11 : a[1]!.val*b[1]!.val ≤ 2^114 := term 1 1
  have h12 : a[1]!.val*b[2]!.val ≤ 2^114 := term 1 2
  have h13 : a[1]!.val*b[3]!.val ≤ 2^114 := term 1 3
  have h20 : a[2]!.val*b[0]!.val ≤ 2^114 := term 2 0
  have h21 : a[2]!.val*b[1]!.val ≤ 2^114 := term 2 1
  have h22 : a[2]!.val*b[2]!.val ≤ 2^114 := term 2 2
  have h23 : a[2]!.val*b[3]!.val ≤ 2^114 := term 2 3
  have h30 : a[3]!.val*b[0]!.val ≤ 2^114 := term 3 0
  have h31 : a[3]!.val*b[1]!.val ≤ 2^114 := term 3 1
  have h32 : a[3]!.val*b[2]!.val ≤ 2^114 := term 3 2
  have h33 : a[3]!.val*b[3]!.val ≤ 2^114 := term 3 3
  obtain ⟨r,hr,he⟩ : ∃ r, FieldElement.mul_four a b = ok r ∧ read7 r = convolution a b := by
    refine ⟨_, by
      unfold FieldElement.mul_four FieldElement.mul_four_loop0
      iterate 4
        apply loop_next
        · apply row_next (by decide) (next_index _ _ (by decide))
          unfold FieldElement.mul_four_loop0_loop0
          run_steps 4 FieldElement.mul_four_loop0_loop0.body
      apply loop_last
      rfl, ?_⟩
    funext i
    fin_cases i <;> mir_simp [read7, convolution]
  refine ⟨r,hr,he,?_⟩
  rw [he]
  intro i
  fin_cases i <;> simp only [convolution, Nat.reducePow] <;> omega

private theorem double_wide (x : U128) (h : x.val * 2 < 2^128) :
    x <<< 1#i32 = ok (UScalar.ofNatCore (x.val * 2) h) := by
  change UScalar.shiftLeft_IScalar x 1#i32 = _
  simp only [UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
    show (1#i32).val ≥ 0 by decide, show (1#i32).toNat = 1 by decide,
    show 1 < UScalarTy.U128.numBits by decide, ite_true]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (x.bv <<< (1 : Nat)).toNat = x.val * 2
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  change x.val * 2 % 2^128 = x.val * 2
  exact Nat.mod_eq_of_lt h

private theorem bind_success {α β : Type} {x : Result α} {f : α → Result β}
    {y : α} {r : β} (hx : x = ok y) (hf : f y = ok r) :
    Std.bind x f = ok r := by
  rw [hx, bind_ok, hf]

private theorem square_four_spec (a : Quad) (ha : quadBound a) :
    ∃ r, FieldElement.square_four a = ok r ∧ read7 r = convolution a a := by
  have term (i j : Fin 4) : a[i.val]!.val*a[j.val]!.val ≤ 2^114 :=
    show _ ≤ (2*B)*(2*B) from Nat.mul_le_mul (Nat.le_of_lt (ha i)) (Nat.le_of_lt (ha j))
  have h00 : a[0]!.val*a[0]!.val ≤ 2^114 := term 0 0
  have h01 : a[0]!.val*a[1]!.val ≤ 2^114 := term 0 1
  have h02 : a[0]!.val*a[2]!.val ≤ 2^114 := term 0 2
  have h03 : a[0]!.val*a[3]!.val ≤ 2^114 := term 0 3
  have h11 : a[1]!.val*a[1]!.val ≤ 2^114 := term 1 1
  have h12 : a[1]!.val*a[2]!.val ≤ 2^114 := term 1 2
  have h13 : a[1]!.val*a[3]!.val ≤ 2^114 := term 1 3
  have h22 : a[2]!.val*a[2]!.val ≤ 2^114 := term 2 2
  have h23 : a[2]!.val*a[3]!.val ≤ 2^114 := term 2 3
  have h33 : a[3]!.val*a[3]!.val ≤ 2^114 := term 3 3
  refine ⟨_, by
    unfold FieldElement.square_four FieldElement.square_four_loop0
    apply loop_next
    · mir_simp [FieldElement.square_four_loop0.body]
      apply bind_success
      · unfold FieldElement.square_four_loop0_loop0
        iterate 3 (apply loop_next; · mir_simp [FieldElement.square_four_loop0_loop0.body, double_wide]; rfl)
        apply loop_last
        rfl
      · rfl
    apply loop_next
    · mir_simp [FieldElement.square_four_loop0.body]
      apply bind_success
      · unfold FieldElement.square_four_loop0_loop0
        iterate 2 (apply loop_next; · mir_simp [FieldElement.square_four_loop0_loop0.body, double_wide]; rfl)
        apply loop_last
        rfl
      · rfl
    apply loop_next
    · mir_simp [FieldElement.square_four_loop0.body]
      apply bind_success
      · unfold FieldElement.square_four_loop0_loop0
        apply loop_next
        · mir_simp [FieldElement.square_four_loop0_loop0.body, double_wide]; rfl
        apply loop_last
        rfl
      · rfl
    apply loop_next
    · mir_simp [FieldElement.square_four_loop0.body]
      apply bind_success
      · unfold FieldElement.square_four_loop0_loop0
        apply loop_last
        rfl
      · rfl
    apply loop_last
    rfl, ?_⟩
  funext i
  fin_cases i <;> mir_simp [read7, convolution] <;> ring

theorem square_four_eq_mul_four (a : Quad) (ha : quadBound a) :
    FieldElement.square_four a = FieldElement.mul_four a a := by
  obtain ⟨r, er, hr⟩ := square_four_spec a ha
  obtain ⟨s, es, hs, _⟩ := mul_four_spec a a ha ha
  rw [er, es]
  apply congrArg ok
  apply array_ext_of_reads
  intro i hi
  apply UScalar.eq_of_val_eq
  exact congrFun (hr.trans hs.symm) (⟨i,hi⟩ : Fin 7)

private def gather (v : Array U128 11#usize) : Array U128 8#usize :=
  Array.make 8#usize [v[0]!,v[1]!,v[2]!,v[3]!,v[4]!,v[5]!,v[6]!,v[7]!]

private def upperCross (l s : Seven) : Nat :=
  (s[4]!.val-l[4]!.val) + B*((s[5]!.val-l[5]!.val) + B*(s[6]!.val-l[6]!.val))

private theorem assemble (l h s : Seven)
    (hl : ∀ i : Fin 7, read7 l i < 2^117) (hh : ∀ i : Fin 7, read7 h i < 2^117)
    (hs : ∀ i : Fin 7, read7 s i < 2^117)
    (hle : ∀ i : Fin 7, read7 l i ≤ read7 s i) :
    ∃ q z, FieldElement.karatsuba_reduce_loop0 l h s (Array.repeat 11#usize 0#u128) 0#usize = ok q ∧
      FieldElement.karatsuba_reduce_loop1 q 8#usize = ok z ∧
      (∀ i < 8, (gather z)[i]!.val < 2^122) ∧
      arrayValue (gather z) + p*upperCross l s + B^4*eval7 (read7 l) =
        eval7 (read7 l) + eval7 (read7 h) + B^4*eval7 (read7 s) := by
  have l0 : l[0]!.val < 2^117 := hl 0
  have l1 : l[1]!.val < 2^117 := hl 1
  have l2 : l[2]!.val < 2^117 := hl 2
  have l3 : l[3]!.val < 2^117 := hl 3
  have l4 : l[4]!.val < 2^117 := hl 4
  have l5 : l[5]!.val < 2^117 := hl 5
  have l6 : l[6]!.val < 2^117 := hl 6
  have h0 : h[0]!.val < 2^117 := hh 0
  have h1 : h[1]!.val < 2^117 := hh 1
  have h2 : h[2]!.val < 2^117 := hh 2
  have h3 : h[3]!.val < 2^117 := hh 3
  have h4 : h[4]!.val < 2^117 := hh 4
  have h5 : h[5]!.val < 2^117 := hh 5
  have h6 : h[6]!.val < 2^117 := hh 6
  have s0 : s[0]!.val < 2^117 := hs 0
  have s1 : s[1]!.val < 2^117 := hs 1
  have s2 : s[2]!.val < 2^117 := hs 2
  have s3 : s[3]!.val < 2^117 := hs 3
  have s4 : s[4]!.val < 2^117 := hs 4
  have s5 : s[5]!.val < 2^117 := hs 5
  have s6 : s[6]!.val < 2^117 := hs 6
  have le0 : l[0]!.val ≤ s[0]!.val := hle 0
  have le1 : l[1]!.val ≤ s[1]!.val := hle 1
  have le2 : l[2]!.val ≤ s[2]!.val := hle 2
  have le3 : l[3]!.val ≤ s[3]!.val := hle 3
  have le4 : l[4]!.val ≤ s[4]!.val := hle 4
  have le5 : l[5]!.val ≤ s[5]!.val := hle 5
  have le6 : l[6]!.val ≤ s[6]!.val := hle 6
  have delta0 := Nat.sub_add_cancel le0
  have delta1 := Nat.sub_add_cancel le1
  have delta2 := Nat.sub_add_cancel le2
  have delta3 := Nat.sub_add_cancel le3
  have delta4 := Nat.sub_add_cancel le4
  have delta5 := Nat.sub_add_cancel le5
  have delta6 := Nat.sub_add_cancel le6
  refine ⟨_, _, by unfold FieldElement.karatsuba_reduce_loop0; run_steps 7 FieldElement.karatsuba_reduce_loop0.body,
    by unfold FieldElement.karatsuba_reduce_loop1; run_steps 3 FieldElement.karatsuba_reduce_loop1.body, ?_, ?_⟩
  · simp only [eight_bounds]
    mir_simp [gather]
    radix_omega
  · simp only [eval7, read7]
    mir_simp [arrayValue, radixValue, gather, upperCross]
    simp only [B, p, Nat.reducePow] at *
    omega -splitNatSub

def lower (a : FieldElement) : Quad := Array.make 4#usize [a[0]!,a[1]!,a[2]!,a[3]!]
def upper (a : FieldElement) : Quad := Array.make 4#usize [a[4]!,a[5]!,a[6]!,a[7]!]

def sumWord (x y : U64) (hx : x.val < B) (hy : y.val < B) : U64 :=
  UScalar.ofNatCore (x.val+y.val) (by change _ < 2^64; unfold B at *; omega)

def halfSum (a : FieldElement) (ha : ValidRust a) : Quad :=
  Array.make 4#usize [
    sumWord a[0]! a[4]! (ha 0 (by decide)) (ha 4 (by decide)),
    sumWord a[1]! a[5]! (ha 1 (by decide)) (ha 5 (by decide)),
    sumWord a[2]! a[6]! (ha 2 (by decide)) (ha 6 (by decide)),
    sumWord a[3]! a[7]! (ha 3 (by decide)) (ha 7 (by decide))]

theorem halves_inside (a : FieldElement) (ha : ValidRust a) :
    quadBound (lower a) ∧ quadBound (upper a) ∧ quadBound (halfSum a ha) := by
  have hb := ha
  valid_bounds hb
  repeat' apply And.intro
  all_goals intro i; fin_cases i <;> mir_simp [lower, upper, halfSum, sumWord, B] <;> omega

private theorem increasing (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) (i : Fin 7)
    (l s : Seven) (hl : read7 l = convolution (lower a) (lower b))
    (hs : read7 s = convolution (halfSum a ha) (halfSum b hb)) :
    read7 l i ≤ read7 s i := by
  rw [hl, hs]
  fin_cases i <;> mir_simp [convolution, lower, halfSum, sumWord]
  all_goals repeat' first | apply Nat.add_le_add | apply Nat.mul_le_mul | exact Nat.le_add_right ..

private theorem halves_value (a : FieldElement) :
    toNatRust a = eval4 (lower a) + B^4 * eval4 (upper a) := by
  mir_simp [toNatRust, arrayValue, radixValue, eval4, lower, upper]
  radix_omega

private theorem halfSum_value (a : FieldElement) (ha : ValidRust a) :
    eval4 (halfSum a ha) = eval4 (lower a) + eval4 (upper a) := by
  mir_simp [eval4, halfSum, lower, upper, sumWord]
  radix_omega

theorem rust_mul_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, FieldElement.mul a b = ok r ∧ ValidRust r ∧ toField r = toField a * toField b := by
  obtain ⟨al,ah,asum⟩ := halves_inside a ha
  obtain ⟨bl,bh,bsum⟩ := halves_inside b hb
  obtain ⟨l,el,hl,lb⟩ := mul_four_spec _ _ al bl
  obtain ⟨h,eh,hh,hbound⟩ := mul_four_spec _ _ ah bh
  obtain ⟨s,es,hs,sbound⟩ := mul_four_spec _ _ asum bsum
  obtain ⟨q,z,eq,ez,hz,mass⟩ := assemble l h s lb hbound sbound
    (fun i => increasing a b ha hb i l s hl hs)
  have product : toNatRust a * toNatRust b + B^4*eval7 (read7 l) =
      eval7 (read7 l) + eval7 (read7 h) + B^4*eval7 (read7 s) + p*eval7 (read7 h) := by
    rw [halves_value a, halves_value b, hl, hh, hs]
    simp only [convolution_value, halfSum_value, B, p, Nat.reducePow]
    ring
  have val : toNatRust a * toNatRust b =
      arrayValue (gather z) + p*(upperCross l s + eval7 (read7 h)) := by
    rw [Nat.mul_add]
    omega
  obtain ⟨r,hr,vr,rel⟩ := rust_carry_reduce_spec (gather z) hz
  have av := ha
  have bv := hb
  valid_bounds av
  valid_bounds bv
  simp only [lower] at el
  simp only [upper] at eh
  simp only [halfSum, sumWord] at es
  refine ⟨r, ?_, vr, ?_⟩
  · mir_simp [FieldElement.mul, FieldElement.karatsuba_reduce, el, eh, es, eq, ez]
    exact hr
  · rw [rel, toField, toField, ← res_mul]
    apply residue_eq.mpr
    rw [val, Nat.add_mul_mod_self_left]

theorem square_eq_mul (a : FieldElement) (ha : ValidRust a) :
    FieldElement.square a = FieldElement.mul a a := by
  obtain ⟨hl, hh, hs⟩ := halves_inside a ha
  have el := square_four_eq_mul_four _ hl
  have eh := square_four_eq_mul_four _ hh
  have es := square_four_eq_mul_four _ hs
  simp only [lower] at el
  simp only [upper] at eh
  simp only [halfSum, sumWord] at es
  valid_bounds ha
  mir_simp [FieldElement.square, FieldElement.mul, el, eh, es]

theorem rust_square_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.square a = ok r ∧ ValidRust r ∧
      toField r = toField a ^ 2 := by
  rw [square_eq_mul a ha]
  simpa only [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_zero,
    Lean.Grind.Semiring.one_mul] using rust_mul_spec a a ha ha

end Curve448Core.FieldProofs
