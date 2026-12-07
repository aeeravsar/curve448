import Curve448Core.EdwardsCoreProofs

/-! The affine basepoint tables and the fixed-base comb. -/

open Aeneas Aeneas.Std Result ControlFlow curve448 curve448.field
open Curve448Math
open scoped BigOperators

namespace Curve448Core.EdwardsProofs

open FieldProofs FieldCompleteProofs
open ScalarCompleteProofs (rust_scalar_to_bytes_spec)
open Edwards (OnCurve ProjEq scalarAction)
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

open FastEdwardsProofs
open Curve448Math.Edwards (Coords Curve scalarAction_onCurve)

local instance (P : Coords) : Decidable (Curve P) := by
  unfold Curve
  infer_instance

attribute [local irreducible] scalarAction

private theorem doubleN_class (n : Nat) (P : Edwards.Coords) (hp : OnCurve P) :
    ∃ hc : OnCurve (doubleN Edwards.double n P),
      pointClass (doubleN Edwards.double n P) hc = (2^n : Nat) • pointClass P hp := by
  induction n with
  | zero => exact ⟨hp, by simp [doubleN]⟩
  | succ n ih =>
    obtain ⟨h, g⟩ := ih
    refine ⟨Edwards.double_complete h, ?_⟩
    simp only [doubleN, pointClass_double h, g, smul_smul, pow_succ']

private abbrev CombTable := Array (Array Affine 16#usize) 4#usize

private def tooth (table : CombTable) (i : Nat) : Edwards.Coords :=
  affineModel (table[i / 4]!)[2^(i % 4)]!

private def combEntry (table : CombTable) (c m : Nat) : Edwards.Coords :=
  affineModel (table[c]!)[m]!

def ValidAffine (P : Affine) : Prop := FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y

instance (P : Affine) : Decidable (ValidAffine P) := by
  unfold ValidAffine
  infer_instance

private def combPredecessor (m : Nat) := m - 2^(Nat.log2 m)

private def combWeight (c m : Nat) : Nat :=
  ∑ k ∈ Finset.range 4, if m.testBit k then 2^(28*(4*c+k)) else 0

private theorem comb_weight_step (c : Fin 4) (m : Fin 16) :
    m.val = 0 ∨ combWeight c.val m.val =
      combWeight c.val (combPredecessor m.val) + 2^(28*(4*c.val+Nat.log2 m.val)) := by
  revert c m
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem comb_certificate :
    ∃ table, edwards.basepoint_tables.BASEPOINT_COMB = ok table ∧
      (∀ (c : Fin 4) (m : Fin 16), ValidAffine (table[c.val]!)[m.val]! ∧
        Curve (combEntry table c.val m.val)) ∧
      ProjEq (tooth table 0) Edwards.basepoint ∧
      (∀ i : Fin 15, ProjEq (tooth table (i.val+1))
        (doubleN Edwards.double 28 (tooth table i.val))) ∧
      (∀ c : Fin 4, ProjEq (combEntry table c.val 0) Edwards.identity) ∧
      ∀ (c : Fin 4) (m : Fin 16), m.val = 0 ∨
        ProjEq (combEntry table c.val m.val)
          (Edwards.add (combEntry table c.val (combPredecessor m.val))
            (tooth table (4*c.val+Nat.log2 m.val))) := by
  refine ⟨_, by
    simp only [edwards.basepoint_tables.BASEPOINT_COMB.eq_def, edwards.EdwardsPoint.BASEPOINT.eq_def,
      edwards.AffinePoint.IDENTITY.eq_def, one_array, bind_ok]; rfl, ?_⟩
  decide +kernel

attribute [local irreducible] doubleN

theorem basepoint_comb_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_COMB = ok table ∧
      ∀ c < 4, ∀ m < 16, ValidAffine (table[c]!)[m]! ∧ OnCurve (affineModel (table[c]!)[m]!) ∧
        ProjEq (affineModel (table[c]!)[m]!) (scalarAction (combWeight c m) Edwards.basepoint) := by
  obtain ⟨table, et, curve, first, step, zero, add⟩ := comb_certificate
  have hc (c m : Nat) (ic : c < 4) (im : m < 16) : OnCurve (combEntry table c m) := by
    exact ⟨(show (1 : PrimeP.F) ≠ 0 from by decide), (curve ⟨c, ic⟩ ⟨m, im⟩).2⟩
  have ht (i : Nat) (hi : i < 16) : OnCurve (tooth table i) := by
    apply hc _ _ (by omega)
    have : i % 4 < 4 := Nat.mod_lt _ (by decide)
    exact Nat.pow_lt_pow_right (by decide) this
  let B := pointClass Edwards.basepoint Edwards.basepoint_onCurve
  have tw (i : Nat) (hi : i < 16) : pointClass (tooth table i) (ht i hi) = (2^(28*i) : Nat) • B := by
    induction i with
    | zero => simpa only [Nat.mul_zero, pow_zero, one_nsmul] using
        pointClass_eq.mpr (first : ProjEq (tooth table 0) Edwards.basepoint)
    | succ i ih =>
      have h := ht i (by omega)
      obtain ⟨hd, gd⟩ := doubleN_class 28 _ h
      have eq := step ⟨i, by omega⟩
      have he : ProjEq (tooth table (i+1)) (doubleN Edwards.double 28 (tooth table i)) := by
        exact eq
      rw [(pointClass_eq (hp := ht (i+1) hi) (hq := hd)).mpr he, gd, ih (by omega),
        smul_smul, Nat.mul_succ, pow_add, Nat.mul_comm (2^28)]
  refine ⟨table, et, fun c hcc m hmm => ⟨(curve ⟨c, hcc⟩ ⟨m, hmm⟩).1, hc c m hcc hmm, ?_⟩⟩
  apply (pointClass_eq (hp := hc c m hcc hmm)
    (hq := scalarAction_onCurve (combWeight c m) Edwards.basepoint_onCurve)).mp
  rw [pointClass_scalarAction (combWeight c m) Edwards.basepoint_onCurve]
  change pointClass (combEntry table c m) (hc c m hcc hmm) = combWeight c m • B
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      have he := zero ⟨c, hcc⟩
      simpa only [combWeight, Nat.zero_testBit, Bool.false_eq_true, ite_false, Finset.sum_const_zero, zero_nsmul,
        ← pointClass_identity] using (pointClass_eq (hp := hc c 0 hcc hmm)
        (hq := Edwards.identity_onCurve)).mpr he
    · have hp : combPredecessor m < m := by
        unfold combPredecessor
        have powPos : 0 < 2^m.log2 := by positivity
        omega
      have logBound : m.log2 < 4 := by
        have mp := Nat.log2_lt (by omega : m ≠ 0) (k := 4)
        exact mp.mpr hmm
      have ib : 4*c + m.log2 < 16 := by omega
      have hprev := hc c (combPredecessor m) hcc (hp.trans hmm)
      have htooth := ht (4*c + m.log2) ib
      have check := (add ⟨c, hcc⟩ ⟨m, hmm⟩).resolve_left hm
      have e : ProjEq (combEntry table c m)
          (Edwards.add (combEntry table c (combPredecessor m)) (tooth table (4*c+m.log2))) := by
        exact check
      rw [(pointClass_eq (hp := hc c m hcc hmm)
          (hq := Edwards.add_complete hprev htooth)).mpr e,
        pointClass_add hprev htooth, ih _ hp (hp.trans hmm), tw _ ib,
        (comb_weight_step ⟨c, hcc⟩ ⟨m, hmm⟩).resolve_left hm, add_nsmul]

private theorem affine_select_loop (table : Array Affine 16#usize) (digit : U8)
    (hd : digit.val < 16) (hv : ∀ i < 16, ValidAffine table[i]!)
    (P : Affine) (hp : ValidAffine P) (i : Usize) (hi : i.val ≤ 16)
    (selected : digit.val < i.val → P = table[digit.val]!) :
    edwards.AffinePoint.select_loop table digit P i = ok table[digit.val]! := by
  by_cases h : i.val < 16
  · let byte := UScalar.cast .U8 i
    have nb : byte.val = i.val := by
      have e := UScalar.cast_inBounds_spec .U8 i (by rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]; omega)
      simpa only [lift, WP.spec_ok, byte] using e
    let bit := if digit = byte then 1#u8 else 0#u8
    let Q := table[i.val]!
    have hQ := hv _ h
    obtain ⟨x, ex, hx, x0, x1⟩ :=
      rust_conditional_assign_spec P.x Q.x bit hp.1 hQ.1
    obtain ⟨y, ey, hy, y0, y1⟩ :=
      rust_conditional_assign_spec P.y Q.y bit hp.2 hQ.2
    let R : Affine := ⟨x,y⟩
    let j := Usize.ofNatCore (i.val+1) (by
      have bound : i.val+1 ≤ (16#usize).val := by change i.val+1 ≤ 16; omega
      exact Nat.lt_of_le_of_lt bound (16#usize).bv.isLt)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    have selected' : digit.val < j.val → R = table[digit.val]! := by
      intro hh
      by_cases e : digit = byte
      · have eq : digit.val = i.val := (congrArg UScalar.val e).trans nb
        simp only [R, x1 (ite_eq_left e), y1 (ite_eq_left e), Q, eq]
      · have neq : digit.val ≠ i.val := fun v => e (UScalar.eq_of_val_eq (v.trans nb.symm))
        have eq : R = P := by
          rw [show R = (⟨x,y⟩ : Affine) from rfl, x0 (ite_eq_right e), y0 (ite_eq_right e)]
        rw [eq, selected (by omega)]
    have tail := affine_select_loop table digit hd hv R ⟨hx,hy⟩ j (by omega) selected'
    unfold edwards.AffinePoint.select_loop at tail ⊢
    apply loop_next (y := (R,j)) _ tail
    simp only [edwards.AffinePoint.select_loop.body, show i < 16#usize from h, ite_true,
      lift, bind_ok, U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq,
      index_ok table i h, ej]
    change (do
      let x ← subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable P.x Q.x bit
      let y ← subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable P.y Q.y bit
      ok (cont ((⟨x,y⟩ : Affine),j) : ControlFlow (Affine × Usize) Affine)) = _
    simp only [ex, ey, bind_tc_ok, R]
  · rw [← selected (by omega)]
    unfold edwards.AffinePoint.select_loop
    apply loop_last
    simp only [edwards.AffinePoint.select_loop.body, show ¬ i < 16#usize from h, ite_false]
termination_by 16-i.val
decreasing_by change 16-(i.val+1) < 16-i.val; omega

theorem rust_affine_select_spec (table : Array Affine 16#usize) (digit : U8)
    (hd : digit.val < 16) (hv : ∀ i < 16, ValidAffine table[i]!) :
    edwards.AffinePoint.select table digit = ok table[digit.val]! := by
  obtain ⟨oneEl, eone, hone, _⟩ := rust_one_spec
  simp only [edwards.AffinePoint.select, edwards.AffinePoint.IDENTITY.eq_def, eone, bind_ok]
  exact affine_select_loop table digit hd hv _ ⟨rust_zero_valid, hone⟩ 0#usize
    (by decide) (fun h => (Nat.not_lt_zero _ h).elim)

private theorem affine_zeroize_succeeds (P : Affine) :
    ∃ R, edwards.AffinePoint.Insts.ZeroizeZeroize.zeroize P = ok R := by
  obtain ⟨x, ex⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) P.x
  obtain ⟨y, ey⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) P.y
  exact ⟨⟨x,y⟩, by simp only [edwards.AffinePoint.Insts.ZeroizeZeroize.zeroize,
    FieldElement.Insts.ZeroizeZeroize.zeroize, ex, ey, bind_ok]⟩

private def fourBits (a b c d : Bool) : Nat :=
  a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat

private def combDigit (bytes : Array U8 56#usize) (c r : Nat) : Nat :=
  fourBits (byteBit bytes (28*(4*c)+r)) (byteBit bytes (28*(4*c+1)+r))
    (byteBit bytes (28*(4*c+2)+r)) (byteBit bytes (28*(4*c+3)+r))

private theorem four_bits_bound (a b c d : Bool) : fourBits a b c d < 16 := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

private theorem packed_comb_bits (a b c d : U8)
    (ha : a.val < 2) (hb : b.val < 2) (hc : c.val < 2) (hd : d.val < 2) :
    ∃ b₁ c₂ d₃ : U8, b <<< 1#i32 = ok b₁ ∧ c <<< 2#i32 = ok c₂ ∧
      d <<< 3#i32 = ok d₃ ∧ (a ||| b₁ ||| c₂ ||| d₃).val =
        fourBits (a.val == 1) (b.val == 1) (c.val == 1) (d.val == 1) := by
  have casesBit (x : U8) (h : x.val < 2) : x = 0#u8 ∨ x = 1#u8 := by
    have hh : x.val = 0 ∨ x.val = 1 := by omega
    exact hh.imp UScalar.eq_of_val_eq UScalar.eq_of_val_eq
  rcases casesBit a ha with rfl | rfl <;>
    rcases casesBit b hb with rfl | rfl <;>
    rcases casesBit c hc with rfl | rfl <;>
    rcases casesBit d hd with rfl | rfl <;>
    exact ⟨_, _, _, rfl, rfl, rfl, rfl⟩

private theorem pick_comb_bit (bytes : Array U8 56#usize) (i shift : Usize) (bit : Nat)
    (hi : i.val = bit / 8) (hs : shift.val = bit % 8) (_h : bit < 448) :
    ∃ x : U8, bytes[i.val]! >>> shift = ok x ∧ (x &&& 1#u8).val < 2 ∧
      ((x &&& 1#u8).val == 1) = byteBit bytes bit := by
  have safe : shift.val < 8 := by omega
  obtain ⟨x, ex, lx, _⟩ := ScalarProofs.spec_exists (U8.ShiftRight_spec bytes[i.val]! shift safe)
  have lx' : (x &&& 1#u8).val = bytes[i.val]!.val / 2^shift.val % 2 := by
    change x.val &&& 1 = _
    rw [Nat.and_one_is_mod, lx, Nat.shiftRight_eq_div_pow]
  exact ⟨x, ex, by rw [lx']; exact Nat.mod_lt _ (by decide), by
    rw [lx', byteBit, Nat.testBit_eq_decide_div_mod_eq, hi, hs]
    simp only [Array.getElem!_Nat_eq]
    exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq, decide_eq_true_eq])⟩

private theorem comb_weight_formula (c : Nat) (a b d e : Bool) :
    combWeight c (fourBits a b d e) =
      (if a then 2^(28*(4*c)) else 0) + (if b then 2^(28*(4*c+1)) else 0) +
      (if d then 2^(28*(4*c+2)) else 0) + (if e then 2^(28*(4*c+3)) else 0) := by
  cases a <;> cases b <;> cases d <;> cases e <;>
    simp [combWeight, Finset.sum_range_succ, fourBits, Nat.testBit]

private def combRow (bytes : Array U8 56#usize) (r : Nat) : Nat :=
  ∑ c ∈ Finset.range 4, combWeight c (combDigit bytes c r)

private theorem comb_row_value (bytes : Array U8 56#usize) :
    (∑ r ∈ Finset.range 28, combRow bytes r * 2^r) =
      readDigits 256 (fun i => bytes.val[i]!.val) 56 := by
  rw [← byte_bits_value]
  change _ = ∑ i ∈ Finset.range (28*16), (byteBit bytes i).toNat * 2^i
  rw [block_sum _ 28 16]
  simp only [combRow, Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [block_sum _ 4 4]
  apply Finset.sum_congr rfl
  intro c hc
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [combDigit, comb_weight_formula, Finset.sum_range_succ, Finset.sum_range_zero,
    zero_add, Nat.add_mul, pow_add]
  cases byteBit bytes (28*(4*c)+r) <;>
    cases byteBit bytes (28*(4*c+1)+r) <;>
    cases byteBit bytes (28*(4*c+2)+r) <;>
    cases byteBit bytes (28*(4*c+3)+r) <;>
    simp

private theorem comb_call_step (bytes : Array U8 56#usize)
    (r : Nat) (hr : r < 28)
    (lo sl hi sh : Usize)
    (nlo : lo.val = r/8) (nsl : sl.val = r%8)
    (nhi : hi.val = (r+28)/8) (nsh : sh.val = (r+28)%8)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table)
    (ht : ∀ c < 4, ∀ m < 16, ValidAffine (table[c]!)[m]! ∧ OnCurve (affineModel (table[c]!)[m]!) ∧
      ProjEq (affineModel (table[c]!)[m]!) (scalarAction (combWeight c m) Edwards.basepoint))
    (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val < 4) :
    ∃ R j, j.val = c.val+1 ∧
      edwards.EdwardsPoint.mul_base_loop0_loop0.body ⟨bytes⟩ lo sl hi sh A c = ok (cont (R,j)) ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha +
        combWeight c.val (combDigit bytes c.val r) • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
  let offset := Usize.ofNat (14*c.val) (by change _ ≤ 4294967295; omega)
  let offset' := Usize.ofNat (14*c.val + 7) (by change _ ≤ 4294967295; omega)
  let i₀ := Usize.ofNat (14*c.val + lo.val) (by change _ ≤ 4294967295; omega)
  let i₁ := Usize.ofNat (14*c.val + hi.val) (by change _ ≤ 4294967295; omega)
  let i₂ := Usize.ofNat (14*c.val + 7 + lo.val) (by change _ ≤ 4294967295; omega)
  let i₃ := Usize.ofNat (14*c.val + 7 + hi.val) (by change _ ≤ 4294967295; omega)
  have off : offset.val = 14*c.val := rfl
  have off' : offset'.val = 14*c.val+7 := rfl
  have ni₀ : i₀.val = 14*c.val+lo.val := rfl
  have ni₁ : i₁.val = 14*c.val+hi.val := rfl
  have ni₂ : i₂.val = 14*c.val+7+lo.val := rfl
  have ni₃ : i₃.val = 14*c.val+7+hi.val := rfl
  have m₀ : 14#usize * c = ok offset := mul_index _ _ _
  have m₁ : offset + 7#usize = ok offset' := next_index _ _ _
  have e₀ : offset + lo = ok i₀ := next_index _ _ _
  have e₁ : offset + hi = ok i₁ := next_index _ _ _
  have e₂ : offset' + lo = ok i₂ := next_index _ _ _
  have e₃ : offset' + hi = ok i₃ := next_index _ _ _
  obtain ⟨a, ea, ha', aEq⟩ := pick_comb_bit bytes i₀ sl (28*(4*c.val)+r)
    (by omega) (by omega) (by omega)
  obtain ⟨b, eb, hb', bEq⟩ := pick_comb_bit bytes i₁ sh (28*(4*c.val+1)+r)
    (by omega) (by omega) (by omega)
  obtain ⟨d, ed, hd', dEq⟩ := pick_comb_bit bytes i₂ sl (28*(4*c.val+2)+r)
    (by omega) (by omega) (by omega)
  obtain ⟨e, ee, he', eEq⟩ := pick_comb_bit bytes i₃ sh (28*(4*c.val+3)+r)
    (by omega) (by omega) (by omega)
  obtain ⟨b₁,d₂,e₃',eb₁,ed₂,ee₃,pk⟩ :=
    packed_comb_bits _ _ _ _ ha' hb' hd' he'
  let digit := (a &&& 1#u8) ||| b₁ ||| d₂ ||| e₃'
  have nd : digit.val = combDigit bytes c.val r := by
    simpa only [combDigit, aEq, bEq, dEq, eEq] using pk
  have bd : digit.val < 16 := nd ▸ four_bits_bound _ _ _ _
  let Q := (table[c.val]!)[digit.val]!
  obtain ⟨vQ, hQ, lQ⟩ := ht c.val hc digit.val bd
  have select := rust_affine_select_spec table[c.val]! digit bd
    (fun i h => (ht c.val hc i h).1)
  obtain ⟨R, eR, vR, lR⟩ := rust_edwards_add_affine_spec A Q ha.1 vQ
  have hR := onCurveRust vR (lR ▸ Edwards.add_complete ha.2 hQ)
  obtain ⟨_, ez⟩ := affine_zeroize_succeeds Q
  let j := Usize.ofNat (c.val+1) (by change _ ≤ 4294967295; omega)
  have ej : c + 1#usize = ok j := next_index _ _ _
  have i₀b : i₀.val < (56#usize).val := by change i₀.val < 56; omega
  have i₁b : i₁.val < (56#usize).val := by change i₁.val < 56; omega
  have i₂b : i₂.val < (56#usize).val := by change i₂.val < 56; omega
  have i₃b : i₃.val < (56#usize).val := by change i₃.val < 56; omega
  refine ⟨R, j, rfl, ?_, hR, ?_⟩
  · simp only [edwards.EdwardsPoint.mul_base_loop0_loop0.body, show c < 4#usize from hc,
      ite_true, m₀, bind_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      e₀, index_ok bytes i₀ i₀b, ea, e₁, index_ok bytes i₁ i₁b, eb, eb₁, m₁, e₂,
      index_ok bytes i₂ i₂b, ed, ed₂, e₃, index_ok bytes i₃ i₃b, ee, ee₃, et,
      index_ok table c hc, ej]
    change (do
      let multiple ← edwards.AffinePoint.select table[c.val]! digit
      let result ← edwards.EdwardsPoint.add_affine A multiple
      let _ ← edwards.AffinePoint.Insts.ZeroizeZeroize.zeroize multiple
      ok (cont (result,j))) = _
    simp only [select, ← show Q = (table[c.val]!)[digit.val]! from rfl, eR, ez, bind_tc_ok]
  · rw [show rustClass R hR = rustClass A ha + pointClass (affineModel Q) hQ by
        simpa only [rustClass, lR] using pointClass_add ha.2 hQ,
      (pointClass_eq (hp := hQ) (hq := scalarAction_onCurve _ Edwards.basepoint_onCurve)).mpr lQ,
      pointClass_scalarAction, nd]

private theorem comb_columns (bytes : Array U8 56#usize)
    (r : Nat) (hr : r < 28)
    (lo sl hi sh : Usize)
    (nlo : lo.val = r/8) (nsl : sl.val = r%8)
    (nhi : hi.val = (r+28)/8) (nsh : sh.val = (r+28)%8)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table)
    (ht : ∀ c < 4, ∀ m < 16, ValidAffine (table[c]!)[m]! ∧ OnCurve (affineModel (table[c]!)[m]!) ∧
      ProjEq (affineModel (table[c]!)[m]!) (scalarAction (combWeight c m) Edwards.basepoint))
    (A : Point) (ha : OnCurveRust A) (c : Usize) (hc : c.val ≤ 4) :
    ∃ R, edwards.EdwardsPoint.mul_base_loop0_loop0 ⟨bytes⟩ A lo sl hi sh c = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha +
        (∑ j ∈ (Finset.range 4).filter (c.val ≤ ·), combWeight j (combDigit bytes j r)) •
          pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
  by_cases h : c.val < 4
  · obtain ⟨S, j, nj, eS, hS, lS⟩ :=
      comb_call_step bytes r hr lo sl hi sh nlo nsl nhi nsh table et ht A ha c h
    obtain ⟨R, eR, hR, lR⟩ :=
      comb_columns bytes r hr lo sl hi sh nlo nsl nhi nsh table et ht S hS j (by omega)
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.EdwardsPoint.mul_base_loop0_loop0 at eR ⊢
      exact loop_next (x := (A,c)) (y := (S,j)) eS eR
    · have parts : (Finset.range 4).filter (c.val ≤ ·) =
          insert c.val ((Finset.range 4).filter (j.val ≤ ·)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        omega
      have fresh : c.val ∉ (Finset.range 4).filter (j.val ≤ ·) := by
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [lR, lS, parts, Finset.sum_insert fresh, add_nsmul, add_assoc]
  · have empty : (Finset.range 4).filter (c.val ≤ ·) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi
      have b := Finset.mem_range.mp hi
      omega
    refine ⟨A, ?_, ha, by rw [empty, Finset.sum_empty, zero_nsmul, add_zero]⟩
    unfold edwards.EdwardsPoint.mul_base_loop0_loop0
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_base_loop0_loop0.body, show ¬ c < 4#usize from h, ite_false]
termination_by 4-c.val
decreasing_by rw [nj]; omega

private def combPrefix (bytes : Array U8 56#usize) (row : Nat) : Nat :=
  ∑ r ∈ (Finset.range 28).filter (row ≤ ·), combRow bytes r * 2^(r-row)

private theorem comb_prefix_step (bytes : Array U8 56#usize) (r : Nat) (hr : r < 28) :
    combPrefix bytes r = 2*combPrefix bytes (r+1) + combRow bytes r := by
  have parts : (Finset.range 28).filter (r ≤ ·) =
      insert r ((Finset.range 28).filter (r+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : r ∉ (Finset.range 28).filter (r+1 ≤ ·) := by simp
  simp only [combPrefix, parts, Finset.sum_insert fresh, Nat.sub_self, pow_zero, Nat.mul_one,
    Finset.mul_sum]
  rw [Nat.add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-r = i-(r+1)+1 by omega, pow_succ]
  ac_rfl

private theorem comb_rows (bytes : Array U8 56#usize)
    (table : CombTable) (et : edwards.basepoint_tables.BASEPOINT_COMB = ok table)
    (ht : ∀ c < 4, ∀ m < 16, ValidAffine (table[c]!)[m]! ∧ OnCurve (affineModel (table[c]!)[m]!) ∧
      ProjEq (affineModel (table[c]!)[m]!) (scalarAction (combWeight c m) Edwards.basepoint))
    (A : Point) (ha : OnCurveRust A) (row : Usize) (hr : row.val ≤ 28)
    (hA : rustClass A ha = combPrefix bytes row.val • pointClass Edwards.basepoint Edwards.basepoint_onCurve) :
    ∃ R, edwards.EdwardsPoint.mul_base_loop0 ⟨bytes⟩ A row = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR =
        combPrefix bytes 0 • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
  suffices all : ∀ (n : Nat) (row : Usize), row.val = n → row.val ≤ 28 →
      ∀ (A : Point) (ha : OnCurveRust A),
        rustClass A ha = combPrefix bytes row.val • pointClass Edwards.basepoint Edwards.basepoint_onCurve →
        ∃ R, edwards.EdwardsPoint.mul_base_loop0 ⟨bytes⟩ A row = ok R ∧
          ∃ hR : OnCurveRust R, rustClass R hR =
            combPrefix bytes 0 • pointClass Edwards.basepoint Edwards.basepoint_onCurve from
    all row.val row rfl hr A ha hA
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro row eq hr A ha hA
    by_cases h : row.val = 0
    · refine ⟨A, ?_, ha, by rw [hA, h]⟩
      unfold edwards.EdwardsPoint.mul_base_loop0
      apply loop_last
      have hz : row = 0#usize := UScalar.eq_of_val_eq h
      simp only [edwards.EdwardsPoint.mul_base_loop0.body, hz, bne_self_eq_false, Bool.false_eq_true,
        ite_false]
    · let r := Usize.ofNatCore (row.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) row.bv.isLt)
      have nr : r.val = row.val-1 := rfl
      have rrow : r.val+1 = row.val := by omega
      have rb : r.val < 28 := by omega
      have er : row - 1#usize = ok r := sub_ok _ _ (by change 1 ≤ row.val; omega)
      let B := pointClass Edwards.basepoint Edwards.basepoint_onCurve
      obtain ⟨D, eD, hD, lD⟩ : ∃ D,
          (if r != 27#usize then edwards.EdwardsPoint.double A else ok A) = ok D ∧
            ∃ hD : OnCurveRust D, rustClass D hD = (2*combPrefix bytes row.val) • B := by
        by_cases endRow : r = 27#usize
        · have endVal : row.val = 28 := by
            have eq : r.val = 27 := congrArg UScalar.val endRow
            omega
          have ep : combPrefix bytes row.val = 0 := by
            rw [endVal, combPrefix]
            have he : (Finset.range 28).filter (28 ≤ ·) = ∅ :=
              Finset.filter_eq_empty_iff.mpr (fun _ hi => Nat.not_le_of_gt (Finset.mem_range.mp hi))
            rw [he, Finset.sum_empty]
          exact ⟨A, by simp [endRow], ha, by rw [hA, ep, Nat.mul_zero]⟩
        · obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve A ha
          refine ⟨D, by simp [endRow, eD], hD, ?_⟩
          rw [show rustClass D hD = (2 : Nat) • rustClass A ha from
            (pointClass_eq_of_eq lD hD.2 (Edwards.double_complete ha.2)).trans (pointClass_double ha.2),
            hA, smul_smul]
      obtain ⟨lo, elo, nlo⟩ := ScalarProofs.spec_exists (Usize.div_spec r (y := 8#usize) (by decide))
      obtain ⟨sl, esl, nsl⟩ := ScalarProofs.spec_exists (Usize.rem_spec r (y := 8#usize) (by decide))
      let t := Usize.ofNat (r.val+28) (by change _ ≤ 4294967295; omega)
      have nt : t.val = r.val+28 := rfl
      have et' : r + 28#usize = ok t := next_index _ _ _
      obtain ⟨hi, ehi, nhi⟩ := ScalarProofs.spec_exists (Usize.div_spec t (y := 8#usize) (by decide))
      obtain ⟨sh, esh, nsh⟩ := ScalarProofs.spec_exists (Usize.rem_spec t (y := 8#usize) (by decide))
      obtain ⟨C, eC, hC, lC⟩ := comb_columns bytes r.val rb lo sl hi sh nlo nsl nhi nsh
        table et ht D hD 0#usize (by decide)
      have classC : rustClass C hC = combPrefix bytes r.val • B := by
        rw [lC, lD, ← add_nsmul, comb_prefix_step bytes r.val rb, rrow]
        rw [show (Finset.range 4).filter ((0#usize).val ≤ ·) = Finset.range 4 by simp]
        rfl
      obtain ⟨R, eR, hR, lR⟩ := ih r.val (by omega) r rfl (by omega) C hC classC
      refine ⟨R, ?_, hR, lR⟩
      unfold edwards.EdwardsPoint.mul_base_loop0 at eR ⊢
      apply loop_next (y := (C,r)) _ eR
      have nonzero : row ≠ 0#usize := fun eq => h (congrArg UScalar.val eq)
      simp only [edwards.EdwardsPoint.mul_base_loop0.body, ite_eq_left (bne_iff_ne.mpr nonzero), er, bind_ok]
      change (do
        let result ← (if r != 27#usize then edwards.EdwardsPoint.double A else ok A)
        let lo ← r / 8#usize
        let sl ← r % 8#usize
        let t ← r + 28#usize
        let hi ← t / 8#usize
        let sh ← t % 8#usize
        let C ← edwards.EdwardsPoint.mul_base_loop0_loop0 ⟨bytes⟩ result lo sl hi sh 0#usize
        ok (cont (C,r))) = _
      simp only [eD, elo, esl, et', ehi, esh, eC, bind_tc_ok]

theorem rust_edwards_mul_base_spec (s : scalar.Scalar) (_hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_base s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) Edwards.basepoint) := by
  obtain ⟨bytes, ebytes, nbytes⟩ := rust_scalar_to_bytes_spec s
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  obtain ⟨table, et, ht⟩ := basepoint_comb_spec
  have hStart : rustClass I hI =
      combPrefix bytes 28 • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
    have empty : (Finset.range 28).filter (28 ≤ ·) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun _ hi => Nat.not_le_of_gt (Finset.mem_range.mp hi))
    rw [show rustClass I hI = 0 from
      (pointClass_eq_of_eq lI hI.2 Edwards.identity_onCurve).trans pointClass_identity,
      combPrefix, empty, Finset.sum_empty, zero_nsmul]
  obtain ⟨R, eR, hR, lR⟩ := comb_rows bytes table et ht I hI 28#usize (by decide) hStart
  refine ⟨R, by simp only [edwards.EdwardsPoint.mul_base, ebytes, zeroize.Zeroizing.new,
      eI, eR, bind_ok], hR, ?_⟩
  apply (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve _ Edwards.basepoint_onCurve)).mp
  rw [pointClass_scalarAction]
  change rustClass R hR = _
  rw [lR, combPrefix, show (Finset.range 28).filter (0 ≤ ·) = Finset.range 28 by simp]
  simp only [Nat.sub_zero]
  rw [comb_row_value]
  have digits (n : Nat) : readDigits 256 (fun i => bytes.val[i]!.val) n =
      ScalarCompleteProofs.digits 256 (fun i => bytes.val[i]!.val) n := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [readDigits, ScalarCompleteProofs.digits, ih]
  rw [digits]
  exact congrArg (fun (n : Nat) => n • pointClass Edwards.basepoint Edwards.basepoint_onCurve) nbytes

end Curve448Core.EdwardsProofs
