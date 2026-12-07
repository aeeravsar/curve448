import Curve448Core.EdwardsBaseProofs

/-! Edwards448 subgroup checks and signed scalar multiplication. -/

open Aeneas Aeneas.Std Result ControlFlow curve448 curve448.field
open Curve448Math
open scoped BigOperators

namespace Curve448Core.EdwardsProofs

open FieldProofs FieldCompleteProofs
open Edwards (OnCurve ProjEq scalarAction)
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 4000
set_option maxHeartbeats 1000000
set_option exponentiation.threshold 1024

open FastEdwardsProofs
open Curve448Math.Edwards (Coords Curve scalarAction_onCurve)

attribute [local irreducible] scalarAction

local instance (P : Coords) : Decidable (Curve P) := by
  unfold Curve
  infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem odd_certificate :
    ∃ table, edwards.basepoint_tables.BASEPOINT_ODD = ok table ∧
      (∀ i : Fin 16, ValidAffine table[i.val]! ∧
        Curve (affineModel table[i.val]!)) ∧
      ProjEq (affineModel table[0]!) Edwards.basepoint ∧
      ∀ i : Fin 15,
        ProjEq (affineModel table[i.val+1]!)
          (Edwards.add (affineModel table[i.val]!) (Edwards.double Edwards.basepoint)) := by
  refine ⟨_, by simp only [edwards.basepoint_tables.BASEPOINT_ODD.eq_def,
    edwards.EdwardsPoint.BASEPOINT.eq_def, one_array, bind_ok]; rfl, ?_⟩
  decide +kernel

theorem basepoint_odd_spec :
    ∃ table, edwards.basepoint_tables.BASEPOINT_ODD = ok table ∧
      ∀ i < 16, ValidAffine table[i]! ∧ OnCurve (affineModel table[i]!) ∧
        ProjEq (affineModel table[i]!) (scalarAction (2*i+1) Edwards.basepoint) := by
  obtain ⟨table, et, curve, first, step⟩ := odd_certificate
  have ht (i : Nat) (hi : i < 16) : OnCurve (affineModel table[i]!) := by
    exact ⟨(show (1 : PrimeP.F) ≠ 0 from by decide), (curve ⟨i, hi⟩).2⟩
  have hb := Edwards.basepoint_onCurve
  have hd := Edwards.double_complete hb
  let B := pointClass Edwards.basepoint hb
  refine ⟨table, et, fun i hi => ⟨(curve ⟨i, hi⟩).1, ht i hi, ?_⟩⟩
  rw [← pointClass_eq (hp := ht i hi) (hq := scalarAction_onCurve _ hb), pointClass_scalarAction]
  change pointClass (affineModel table[i]!) (ht i hi) = (2*i+1) • B
  induction i with
  | zero =>
    simpa only [Nat.mul_zero, Nat.zero_add, one_nsmul] using
      (pointClass_eq (hp := ht 0 hi) (hq := hb)).mpr first
  | succ i ih =>
    have h := ht i (by omega)
    have step' : ProjEq (affineModel table[i+1]!)
        (Edwards.add (affineModel table[i]!) (Edwards.double Edwards.basepoint)) := by
      exact step ⟨i, by omega⟩
    rw [(pointClass_eq (hp := ht (i+1) hi) (hq := Edwards.add_complete h hd)).mpr step',
      pointClass_add h hd, ih (by omega), pointClass_double hb, ← add_nsmul]
    congr 1

theorem scalar_minus_one :
    ∃ s, scalar.Scalar.MINUS_ONE = ok s ∧ ScalarProofs.ValidRust s ∧ ScalarProofs.toNatRust s + 1 = q := by
  let s := scalar.Q.set 0#usize 2556006723728458994#u64
  refine ⟨s, ?_, ?_, ?_⟩
  · have hread : Array.index_usize scalar.Q 0#usize = ok 2556006723728458995#u64 := by
      rw [index_ok scalar.Q 0#usize (by decide), scalar.Q.eq_def]
      rfl
    have hsub : 2556006723728458995#u64 - 1#u64 = ok 2556006723728458994#u64 :=
      sub_ok _ _ (by decide)
    have hw : Array.update scalar.Q 0#usize 2556006723728458994#u64 = ok s :=
      update_ok scalar.Q 0#usize _ (by decide)
    simp only [scalar.Scalar.MINUS_ONE.eq_def, scalar.Q_MINUS_ONE.eq_def, hread, hsub, hw, bind_ok]
  · unfold s ScalarProofs.ValidRust
    rw [scalar.Q.eq_def]
    decide
  · unfold s
    rw [scalar.Q.eq_def]
    decide


open FastEdwardsProofs
open Curve448Math.Edwards (projEq_refl projEq_trans projEq_symm)

def OddTable (P : Point) (hp : OnCurveRust P) {N : Usize} (odd : Array Point N)
    (count : Nat) : Prop :=
  ∀ i < count, ∃ h : OnCurveRust odd[i]!, rustClass odd[i]! h = (2*i+1) • rustClass P hp

private theorem odd_multiples_loop_spec (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (ed : rustClass D hd = (2 : Nat) • rustClass P hp)
    {N : Usize} (odd : Array Point N) (i : Usize) (hi : 1 ≤ i.val) (hin : i.val ≤ N.val)
    (hodd : OddTable P hp odd i.val) :
    ∃ out, edwards.EdwardsPoint.odd_multiples_loop D odd i = ok out ∧
      OddTable P hp out N.val := by
  by_cases h : i.val < N.val
  · let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have ek : i - 1#usize = ok k := sub_ok _ _ hi
    obtain ⟨hK, lK⟩ := hodd k.val (by omega)
    obtain ⟨A, ea, ha, la⟩ := rust_edwards_add_onCurve odd[k.val]! D hK hd
    let j := Usize.ofNatCore (i.val + 1)
      (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ N.val) N.bv.isLt)
    have hj : j.val = i.val + 1 := rfl
    have ej : i + 1#usize = ok j := add_ok i 1#usize j.bv.isLt
    let odd' := odd.set i A
    have hodd' : OddTable P hp odd' j.val := by
      intro t ht
      by_cases eq : i.val = t
      · rw [read_set odd i A t eq (by omega)]
        refine ⟨ha, ?_⟩
        have classA : rustClass A ha = rustClass odd[k.val]! hK + rustClass D hd := by
          exact (pointClass_eq_of_eq la ha.2 _).trans (pointClass_add hK.2 hd.2)
        rw [classA, lK, ed, ← add_nsmul]
        congr 1
        omega
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact hodd t (by omega)
    obtain ⟨out, eout, hout⟩ := odd_multiples_loop_spec P D hp hd ed odd' j
      (by omega) (by omega) hodd'
    refine ⟨out, ?_, hout⟩
    unfold edwards.EdwardsPoint.odd_multiples_loop at eout ⊢
    apply loop_next (y := (odd', j)) _ eout
    simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show i < N from h, ite_true,
      ek, bind_ok, index_ok odd k (by omega), ea, update_ok odd i A h, ej, odd']
  · have ei : i.val = N.val := by omega
    exact ⟨odd, by
      unfold edwards.EdwardsPoint.odd_multiples_loop
      apply loop_last
      simp only [edwards.EdwardsPoint.odd_multiples_loop.body, show ¬ i < N from h, ite_false],
      ei ▸ hodd⟩
termination_by N.val - i.val
decreasing_by change N.val-(i.val+1) < N.val-i.val; omega

theorem odd_multiples_spec (P : Point) (hp : OnCurveRust P)
    (N : Usize) (hn : 1 ≤ N.val) :
    ∃ odd, edwards.EdwardsPoint.odd_multiples N P = ok odd ∧ OddTable P hp odd N.val := by
  obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve P hp
  have ed : rustClass D hD = (2 : Nat) • rustClass P hp := by
    simpa only [rustClass, lD] using pointClass_double hp.2
  obtain ⟨odd, eo, ho⟩ := odd_multiples_loop_spec P D hp hD ed
    (Array.repeat N P) 1#usize (by decide) hn (by
      intro i hi
      have e : i = 0 := by change i < 1 at hi; omega
      subst i
      rw [read_repeat P 0 (by omega)]
      exact ⟨hp, (one_nsmul _).symm⟩)
  exact ⟨odd, by simp only [edwards.EdwardsPoint.odd_multiples, eD, bind_ok, eo], ho⟩

private theorem odd_index_spec (digit : I8) (hd : digit.val.natAbs < 32) :
    ∃ idx, edwards.odd_index digit = ok idx ∧ idx.val = digit.val.natAbs / 2 := by
  have habs :
      ∃ x : I8, (if digit < 0#i8 then -. digit else ok digit) = ok x ∧
        x.val = (digit.val.natAbs : Int) := by
    by_cases h : digit < 0#i8
    · have hn : digit ≠ IScalar.min .I8 := by
        intro e
        rw [IScalar.min_IScalarTy_I8_eq, I8.min_eq] at e
        omega
      obtain ⟨x, ex, nx⟩ := ScalarProofs.spec_exists (IScalar.neg_step digit hn)
      exact ⟨x, by simpa only [h, ite_true, HNeg.hNeg] using ex, by
        change digit.val < 0 at h
        omega⟩
    · refine ⟨digit, by simp only [h, ite_false], ?_⟩
      change ¬ digit.val < 0 at h
      omega
  obtain ⟨x, ex, hx⟩ := habs
  let a := IScalar.hcast .U8 x
  have na : (a.val : Int) = x.val := by
    have bound : 0 ≤ x.val ∧ x.val ≤ UScalar.max .U8 := by
      rw [hx]
      rw [UScalar.max_UScalarTy_U8_eq, U8.max_eq]
      omega
    simpa only [WP.spec_ok, lift, a] using IScalar.hcast_inBounds_spec .U8 x bound
  obtain ⟨b, eb, nb, _⟩ := ScalarProofs.spec_exists
    (U8.ShiftRight_IScalar_spec a 1#i32 (by decide) (by decide))
  refine ⟨core.convert.num.FromUsizeU8.from b, ?_, ?_⟩
  · simp only [edwards.odd_index, ex, bind_ok, lift, ← show a = IScalar.hcast .U8 x from rfl, eb]
  · rw [core.convert.num.FromUsizeU8.from_val_eq, nb, Nat.shiftRight_eq_div_pow]
    change a.val / 2 = digit.val.natAbs / 2
    congr 1
    omega

private theorem add_signed_spec (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Point N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hd : digit.val.natAbs < 32) (hr : digit.val.natAbs / 2 < N.val)
    (parity : digit.val.natAbs % 2 = 1) :
    ∃ R, edwards.EdwardsPoint.add_signed A odd.to_slice digit = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  obtain ⟨idx, ei, ni⟩ := odd_index_spec digit hd
  have hi : idx.val < N.val := ni ▸ hr
  obtain ⟨hK, lK⟩ := ho idx.val hi
  have er : Slice.index_usize odd.to_slice idx = ok odd[idx.val]! := by
    have ib : idx.val < odd.to_slice.val.length := by simpa using hi
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem ib,
      Array.getElem!_Nat_eq, ← Array.val_to_slice, getElem!_pos odd.to_slice.val idx.val ib]
  have coeff : 2 * idx.val + 1 = digit.val.natAbs := by omega
  rw [coeff] at lK
  by_cases hn : digit < 0#i8
  · obtain ⟨R, eR, vR, lR⟩ := rust_edwards_sub_spec A odd[idx.val]! ha.1 hK.1
    have hR := onCurveRust vR (lR ▸ Edwards.add_complete ha.2 (Edwards.neg_onCurve hK.2))
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed, ei, er, hn, ite_true, eR, bind_ok],
      hR, ?_⟩
    change digit.val < 0 at hn
    have sign : - (digit.val.natAbs : Int) = digit.val := by omega
    rw [show rustClass R hR = rustClass A ha + -rustClass odd[idx.val]! hK from
      (pointClass_eq_of_eq lR hR.2 (Edwards.add_complete ha.2 (Edwards.neg_onCurve hK.2))).trans
        ((pointClass_add ha.2 (Edwards.neg_onCurve hK.2)).trans (by rw [pointClass_neg hK.2])),
      lK, ← natCast_zsmul, ← neg_zsmul, sign]
  · obtain ⟨R, eR, hR, lR⟩ := rust_edwards_add_onCurve A odd[idx.val]! ha hK
    refine ⟨R, by simp only [edwards.EdwardsPoint.add_signed, ei, er, hn, ite_false, eR, bind_ok],
      hR, ?_⟩
    change ¬ digit.val < 0 at hn
    have sign : (digit.val.natAbs : Int) = digit.val := by omega
    rw [show rustClass R hR = rustClass A ha + rustClass odd[idx.val]! hK from
      (pointClass_eq_of_eq lR hR.2 (Edwards.add_complete ha.2 hK.2)).trans (pointClass_add ha.2 hK.2),
      lK, ← natCast_zsmul, sign]

private theorem order_doublings (A : Point) (ha : OnCurveRust A) (n : U8) :
    ∃ R, edwards.EdwardsPoint.is_torsion_free_loop0_loop0 A n = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = (2^n.val : Nat) • rustClass A ha := by
  by_cases h : n = 0#u8
  · subst n
    refine ⟨A, ?_, ha, by simp⟩
    unfold edwards.EdwardsPoint.is_torsion_free_loop0_loop0
    apply loop_last
    rfl
  · have hn : 0 < n.val := by
      have nz : n.val ≠ 0 := fun hz => h (UScalar.eq_of_val_eq hz)
      omega
    let k := UScalar.ofNatCore (ty := .U8) (n.val-1)
      (Nat.lt_of_le_of_lt (Nat.sub_le ..) n.bv.isLt)
    have nk : k.val = n.val-1 := rfl
    have kn : k.val+1 = n.val := by omega
    have ek : n - 1#u8 = ok k := sub_ok _ _ (by change 1 ≤ n.val; omega)
    obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve A ha
    obtain ⟨R, eR, hR, lR⟩ := order_doublings D hD k
    refine ⟨R, ?_, hR, ?_⟩
    · unfold edwards.EdwardsPoint.is_torsion_free_loop0_loop0 at eR ⊢
      apply loop_next (y := (D, k)) _ eR
      simp only [edwards.EdwardsPoint.is_torsion_free_loop0_loop0.body,
        ite_eq_left (bne_iff_ne.mpr h), eD, ek, bind_ok]
    · have d : rustClass D hD = (2 : Nat) • rustClass A ha := by
        simpa only [rustClass, lD] using pointClass_double ha.2
      rw [lR, d, smul_smul, ← pow_succ, kn]
termination_by n.val
decreasing_by change n.val-1 < n.val; omega

private def orderPrefix (i : Nat) : Int :=
  (edwards.ORDER_CHAIN.val.take i).foldl
    (fun acc (doublings, digit) => acc * 2 ^ doublings.val + digit.val) 1

private theorem orderPrefix_succ (i : Nat) (hi : i < 40) :
    orderPrefix (i+1) = orderPrefix i * 2 ^ edwards.ORDER_CHAIN[i]!.1.val +
      edwards.ORDER_CHAIN[i]!.2.val := by
  unfold orderPrefix
  have h : i < edwards.ORDER_CHAIN.val.length := by simpa using hi
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [Array.getElem!_Nat_eq, getElem!_pos edwards.ORDER_CHAIN.val i h]

private theorem order_digit_valid (i : Fin 40) :
    let d := edwards.ORDER_CHAIN[i.val]!.2.val.natAbs
    d < 16 ∧ d % 2 = 1 := by
  revert i
  rw [edwards.ORDER_CHAIN.eq_def]
  decide +kernel

private theorem order_loop_spec (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    (odd : Array Point 8#usize) (ho : OddTable P hp odd 8)
    (i : Usize) (hi : i.val ≤ 40) (hA : rustClass A ha = orderPrefix i.val • rustClass P hp) :
    ∃ R, edwards.EdwardsPoint.is_torsion_free_loop0 odd A i = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = evalOrderChain • rustClass P hp := by
  by_cases h : i.val < 40
  · let e := edwards.ORDER_CHAIN[i.val]!
    obtain ⟨D, eD, hD, lD⟩ := order_doublings A ha e.1
    have checked := order_digit_valid ⟨i.val, h⟩
    change e.2.val.natAbs < 16 ∧ e.2.val.natAbs % 2 = 1 at checked
    obtain ⟨bound, oddDigit⟩ := checked
    obtain ⟨S, eS, hS, lS⟩ := add_signed_spec D P hD hp odd ho e.2
      (by omega)
      (by change e.2.val.natAbs / 2 < 8; omega) oddDigit
    let j := Usize.ofNat (i.val+1) (by change _ ≤ 4294967295; omega)
    have nj : j.val = i.val+1 := rfl
    have ej : i + 1#usize = ok j := next_index _ _ _
    have hs : rustClass S hS = orderPrefix j.val • rustClass P hp := by
      rw [lS, lD, hA, nj, orderPrefix_succ _ h, ← natCast_zsmul, smul_smul, ← add_zsmul]
      push_cast
      change (_ + e.2.val) • rustClass P hp = (orderPrefix i.val * 2^e.1.val + e.2.val) • rustClass P hp
      rw [mul_comm (2^e.1.val : Int)]
    obtain ⟨R, eR, hR, lR⟩ := order_loop_spec S P hS hp odd ho j (by omega) hs
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.is_torsion_free_loop0 at eR ⊢
    apply loop_next (y := (S,j)) _ eR
    have inside : i < Slice.len edwards.ORDER_CHAIN.to_slice := by
      change i.val < (Slice.len edwards.ORDER_CHAIN.to_slice).val
      simpa using h
    simp only [edwards.EdwardsPoint.is_torsion_free_loop0.body, lift, bind_ok, inside, ite_true,
      index_ok edwards.ORDER_CHAIN i h, ← show e = edwards.ORDER_CHAIN[i.val]! from rfl, ej]
    change (do
      let D ← edwards.EdwardsPoint.is_torsion_free_loop0_loop0 A e.1
      let S ← edwards.EdwardsPoint.add_signed D odd.to_slice e.2
      ok (cont (S,j))) = _
    simp only [eD, eS, bind_tc_ok]
  · have eq : i.val = 40 := by omega
    refine ⟨A, ?_, ha, ?_⟩
    · unfold edwards.EdwardsPoint.is_torsion_free_loop0
      apply loop_last
      have outside : ¬ i < Slice.len edwards.ORDER_CHAIN.to_slice := by
        change ¬ i.val < (Slice.len edwards.ORDER_CHAIN.to_slice).val
        simpa using h
      simp only [edwards.EdwardsPoint.is_torsion_free_loop0.body, lift, bind_ok, outside, ite_false]
    · rw [hA, eq, orderPrefix, evalOrderChain, List.take_of_length_le (by simp)]
termination_by 40 - i.val
decreasing_by change 40 - (i.val + 1) < 40 - i.val; omega

theorem rust_edwards_is_torsion_free_spec (P : Point) (hp : OnCurveRust P) :
    ∃ c, edwards.EdwardsPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ ProjEq (scalarAction q (toModelPoint P)) Edwards.identity) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  obtain ⟨odd, eo, ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
  obtain ⟨R, eR, hR, lR⟩ := order_loop_spec P P hp hp odd ho 0#usize (by decide)
    (by change rustClass P hp = (1 : Int) • rustClass P hp; rw [one_zsmul])
  obtain ⟨I, ei, hi, li⟩ := rust_edwards_identity_spec
  obtain ⟨_, ez⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    edwards.EdwardsPoint.Insts.ZeroizeZeroize
    (fun A => ⟨I, (rust_edwards_zeroize_spec A).trans ei⟩) odd
  have he := rust_edwards_ct_eq_spec R I hR hi
  rw [li] at he
  have relation : ProjEq (toModelPoint R) Edwards.identity ↔
      ProjEq (scalarAction q (toModelPoint P)) Edwards.identity := by
    rw [← pointClass_eq (hp := hR.2) (hq := Edwards.identity_onCurve),
      ← pointClass_eq (hp := Curve448Math.Edwards.scalarAction_onCurve q hp.2)
        (hq := Edwards.identity_onCurve), pointClass_scalarAction q hp.2]
    change (rustClass R hR = _) ↔ _
    rw [lR, evalOrderChain_eq, natCast_zsmul]
  refine ⟨if ProjEq (toModelPoint R) Edwards.identity then 1#u8 else 0#u8,
    by simp only [edwards.EdwardsPoint.is_torsion_free, eo, eR, ez, ei, he, bind_ok],
    ?_, ?_⟩
  · by_cases hp : ProjEq (toModelPoint R) Edwards.identity
    · simp [hp, relation.mp hp]
    · simp [hp, mt relation.mpr hp]
  · split <;> simp


/-! ### Signed additions and binary Horner evaluation -/

theorem pointClass_rust_double (P D : Point) (hp : OnCurveRust P) (hd : OnCurveRust D)
    (e : toModelPoint D = Edwards.double (toModelPoint P)) :
    rustClass D hd = (2 : Int) • rustClass P hp := by
  change rustClass D hd = ((2 : Nat) : Int) • rustClass P hp
  rw [natCast_zsmul]
  simpa only [rustClass, e] using pointClass_double hp.2

theorem signed_or_zero (A P : Point) (ha : OnCurveRust A) (hp : OnCurveRust P)
    {N : Usize} (odd : Array Point N) (ho : OddTable P hp odd N.val) (digit : I8)
    (hbound : digit.val = 0 ∨ digit.val.natAbs % 2 = 1 ∧ digit.val.natAbs < 2*N.val)
    (hn : N.val ≤ 16) :
    ∃ R, (if digit != 0#i8 then edwards.EdwardsPoint.add_signed A odd.to_slice digit else ok A) = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha + digit.val • rustClass P hp := by
  rcases hbound with zero | ⟨oddDigit,bound⟩
  · have h : digit = 0#i8 := IScalar.eq_of_val_eq zero
    refine ⟨A, by simp [h], ha, ?_⟩
    rw [zero, zero_zsmul, add_zero]
  · obtain ⟨R, eR, hR, lR⟩ := add_signed_spec A P ha hp odd ho digit (by omega) (by omega) oddDigit
    have nz : digit ≠ 0#i8 := by
      intro e
      rw [e] at oddDigit
      exact (by decide : ¬ (0#i8).val.natAbs % 2 = 1) oddDigit
    exact ⟨R, by simpa only [ite_eq_left (bne_iff_ne.mpr nz)] using eR, hR, lR⟩

private theorem affine_signed_add (A : Point) (ha : OnCurveRust A) (digit : I8)
    (hbound : digitBound 6 digit)
    (table : Array Affine 16#usize) (et : edwards.basepoint_tables.BASEPOINT_ODD = ok table)
    (ht : ∀ i < 16, ValidAffine table[i]! ∧ OnCurve (affineModel table[i]!) ∧
      ProjEq (affineModel table[i]!) (scalarAction (2*i+1) Edwards.basepoint)) (bit : Usize) :
    ∃ R, (do
      if digit > 0#i8 then
        let a ← edwards.basepoint_tables.BASEPOINT_ODD
        let i ← edwards.odd_index digit
        let P ← Array.index_usize a i
        let R ← edwards.EdwardsPoint.add_affine A P
        ok (cont (R,bit) : ControlFlow (Point × Usize) Point)
      else if digit < 0#i8 then
        let a ← edwards.basepoint_tables.BASEPOINT_ODD
        let i ← edwards.odd_index digit
        let P ← Array.index_usize a i
        let R ← edwards.EdwardsPoint.sub_affine A P
        ok (cont (R,bit))
      else ok (cont (A,bit))) = ok (cont (R,bit)) ∧
      ∃ hR : OnCurveRust R, rustClass R hR = rustClass A ha +
        digit.val • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
  rcases hbound with zero | ⟨parity, bound⟩
  · have h : digit = 0#i8 := IScalar.eq_of_val_eq zero
    exact ⟨A, by simp [h], ha, by rw [zero, zero_zsmul, add_zero]⟩
  · change digit.val.natAbs < 32 at bound
    obtain ⟨idx, ei, ni⟩ := odd_index_spec digit bound
    have hi : idx.val < 16 := by omega
    let Q := table[idx.val]!
    obtain ⟨vQ, hQ, lQ⟩ := ht idx.val hi
    have coeff : 2*idx.val+1 = digit.val.natAbs := by omega
    have linear : pointClass (affineModel Q) hQ =
        (digit.val.natAbs : Int) • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
      rw [(pointClass_eq (hp := hQ) (hq := scalarAction_onCurve _ Edwards.basepoint_onCurve)).mpr lQ,
        pointClass_scalarAction, coeff, natCast_zsmul]
    by_cases sign : 0#i8 < digit
    · obtain ⟨R, eR, vR, lR⟩ := rust_edwards_add_affine_spec A Q ha.1 vQ
      have hR := onCurveRust vR (lR ▸ Edwards.add_complete ha.2 hQ)
      refine ⟨R, ?_, hR, ?_⟩
      · simp only [sign, ite_true, et, ei, index_ok table idx hi, bind_ok]
        change (do let S ← A.add_affine Q; ok (cont (S,bit))) = _
        simp only [eR, bind_tc_ok]
      · change 0 < digit.val at sign
        have abs : (digit.val.natAbs : Int) = digit.val := by omega
        rw [show rustClass R hR = rustClass A ha + pointClass (affineModel Q) hQ from
          (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_add ha.2 hQ), linear, abs]
    · have neg : digit < 0#i8 := by
        change digit.val < 0
        change ¬ 0 < digit.val at sign
        omega
      obtain ⟨R, eR, vR, lR⟩ := rust_edwards_sub_affine_spec A Q ha.1 vQ
      have hR := onCurveRust vR (lR ▸ Edwards.add_complete ha.2 (Edwards.neg_onCurve hQ))
      refine ⟨R, ?_, hR, ?_⟩
      · simp only [sign, ite_false, neg, ite_true, et, ei, index_ok table idx hi, bind_ok]
        change (do let S ← A.sub_affine Q; ok (cont (S,bit))) = _
        simp only [eR, bind_tc_ok]
      · change digit.val < 0 at neg
        have abs : - (digit.val.natAbs : Int) = digit.val := by omega
        rw [show rustClass R hR = rustClass A ha + pointClass (Edwards.neg (affineModel Q))
            (Edwards.neg_onCurve hQ) from
          (pointClass_eq_of_eq lR hR.2 _).trans (pointClass_add ha.2 (Edwards.neg_onCurve hQ)),
          pointClass_neg hQ, linear, ← neg_zsmul, abs]

def suffixValue (digits : Array I8 447#usize) (bit : Nat) : Int :=
  ∑ i ∈ (Finset.range 447).filter (bit ≤ ·), digits[i]!.val * (2 : Int)^(i-bit)

theorem suffix_zero (digits : Array I8 447#usize) (bit len : Nat) (hb : len ≤ bit)
    (hz : ∀ i, len ≤ i → i < 447 → digits[i]!.val = 0) :
    suffixValue digits bit = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  rw [hz i (hb.trans hi.2) hi.1, zero_mul]

theorem suffix_step (digits : Array I8 447#usize) (bit : Nat) (hb : bit < 447) :
    suffixValue digits bit = 2*suffixValue digits (bit+1) + digits[bit]!.val := by
  have parts : (Finset.range 447).filter (bit ≤ ·) =
      insert bit ((Finset.range 447).filter (bit+1 ≤ ·)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
    omega
  have fresh : bit ∉ (Finset.range 447).filter (bit+1 ≤ ·) := by simp
  simp only [suffixValue, parts, Finset.sum_insert fresh, Nat.sub_self, pow_zero, mul_one,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  rw [show i-bit = i-(bit+1)+1 by omega, pow_succ]
  ac_rfl

theorem suffix_at_zero (digits : Array I8 447#usize) :
    suffixValue digits 0 = digitValue digits := by
  simp [suffixValue, digitValue]

private theorem double_scalar_loop (P : Point) (hp : OnCurveRust P)
    (aDigits bDigits : Array I8 447#usize)
    (aBound : ∀ i < 447, digitBound 5 aDigits[i]!)
    (bBound : ∀ i < 447, digitBound 6 bDigits[i]!)
    (aOdd : Array Point 8#usize) (aSpec : OddTable P hp aOdd 8)
    (bOdd : Array Affine 16#usize) (ebOdd : edwards.basepoint_tables.BASEPOINT_ODD = ok bOdd)
    (bSpec : ∀ i < 16, ValidAffine bOdd[i]! ∧ OnCurve (affineModel bOdd[i]!) ∧
      ProjEq (affineModel bOdd[i]!) (scalarAction (2*i+1) Edwards.basepoint))
    (len : Usize) (hLen : len.val ≤ 447)
    (zA : suffixValue aDigits len.val = 0) (zB : suffixValue bDigits len.val = 0)
    (acc : Point) (hAcc : OnCurveRust acc) (bit : Usize) (hBit : bit.val ≤ len.val)
    (hSum : rustClass acc hAcc = suffixValue aDigits bit.val • rustClass P hp +
      suffixValue bDigits bit.val • pointClass Edwards.basepoint Edwards.basepoint_onCurve) :
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop aDigits bDigits aOdd len acc bit =
      ok R ∧ ∃ hR : OnCurveRust R, rustClass R hR = digitValue aDigits • rustClass P hp +
        digitValue bDigits • pointClass Edwards.basepoint Edwards.basepoint_onCurve := by
  by_cases h : bit = 0#usize
  · subst bit
    refine ⟨acc, ?_, hAcc, by simpa only [show (0#usize).val = 0 from rfl, suffix_at_zero] using hSum⟩
    unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop
    apply loop_last
    rfl
  · have nonzero : bit.val ≠ 0 := fun z => h (UScalar.eq_of_val_eq z)
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 447 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    let B := pointClass Edwards.basepoint Edwards.basepoint_onCurve
    obtain ⟨D, eD, hD, lD⟩ : ∃ D,
        (if bit != len then edwards.EdwardsPoint.double acc else ok acc) = ok D ∧
        ∃ hD : OnCurveRust D, rustClass D hD = (2 : Int) • rustClass acc hAcc := by
      by_cases first : bit = len
      · subst bit
        exact ⟨acc, by simp, hAcc, by simp [hSum, zA, zB]⟩
      · obtain ⟨D, eD, hD, lD⟩ := rust_edwards_double_onCurve acc hAcc
        exact ⟨D, by simpa [first] using eD, hD, pointClass_rust_double _ _ hAcc hD lD⟩
    obtain ⟨T, eT, hT, lT⟩ := signed_or_zero D P hD hp aOdd aSpec aDigits[j.val]!
      (aBound _ jb) (by decide)
    obtain ⟨S, eS, hS, lS⟩ := affine_signed_add T hT bDigits[j.val]! (bBound _ jb) bOdd ebOdd bSpec j
    have next : rustClass S hS = suffixValue aDigits j.val • rustClass P hp +
        suffixValue bDigits j.val • B := by
      rw [lS, lT, lD, hSum, smul_add, smul_smul, smul_smul,
        suffix_step aDigits j.val jb, suffix_step bDigits j.val jb, jb₁, add_zsmul, add_zsmul]
      ac_rfl
    obtain ⟨R,eR,hR,lR⟩ := double_scalar_loop P hp aDigits bDigits aBound bBound aOdd aSpec
      bOdd ebOdd bSpec len hLen zA zB S hS j (by omega) next
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop at eR ⊢
    apply loop_next (y := (S,j)) _ eR
    change edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop.body
      aDigits bDigits aOdd len acc bit = _
    simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint_loop.body,
      ite_eq_left (bne_iff_ne.mpr h), lift, bind_ok]
    change (do
      let D ← (if bit != len then edwards.EdwardsPoint.double acc else ok acc)
      let j ← bit - 1#usize
      let a ← Array.index_usize aDigits j
      let T ← (if a != 0#i8 then edwards.EdwardsPoint.add_signed D aOdd.to_slice a else ok D)
      let b ← Array.index_usize bDigits j
      if b > 0#i8 then
        let table ← edwards.basepoint_tables.BASEPOINT_ODD
        let i ← edwards.odd_index b
        let p ← Array.index_usize table i
        let S ← edwards.EdwardsPoint.add_affine T p
        ok (cont (S,j))
      else if b < 0#i8 then
        let table ← edwards.basepoint_tables.BASEPOINT_ODD
        let i ← edwards.odd_index b
        let p ← Array.index_usize table i
        let S ← edwards.EdwardsPoint.sub_affine T p
        ok (cont (S,j))
      else ok (cont (T,j))) = _
    simp only [eD, ej, index_ok aDigits j jb, index_ok bDigits j jb, eT, bind_tc_ok]
    simp only [bind_tc_eq] at eS ⊢
    exact eS
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

theorem rust_edwards_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : Point) (b : scalar.Scalar) (hp : OnCurveRust P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R)
        (Edwards.add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) Edwards.basepoint)) := by
  obtain ⟨ad,al,ea,hal,na,va,za,_⟩ := wnaf_spec a ha 5#usize (by decide) (by decide)
  obtain ⟨bd,bl,eb,hbl,nb,vb,zb,_⟩ := wnaf_spec b hb 6#usize (by decide) (by decide)
  obtain ⟨ao,eo,ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
  obtain ⟨bo,ebo,hbo⟩ := basepoint_odd_spec
  obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
  let len := core.cmp.impls.OrdUsize.max al bl
  have nlen : len.val = max al.val bl.val := core.cmp.impls.OrdUsize.max_val ..
  have hlen : len.val ≤ 447 := by rw [nlen]; exact max_le hal hbl
  have zea := suffix_zero ad len.val al.val (nlen ▸ Nat.le_max_left al.val bl.val) za
  have zeb := suffix_zero bd len.val bl.val (nlen ▸ Nat.le_max_right al.val bl.val) zb
  obtain ⟨R, eR, hR, lR⟩ := double_scalar_loop P hp ad bd va vb ao ho bo ebo hbo len hlen zea zeb
    I hI len le_rfl (by simp [rustClass, lI, pointClass_identity, zea, zeb])
  refine ⟨R, ?_, hR, ?_⟩
  · simp only [edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint, ea, eb, eo, lift, bind_ok, eI]
    exact eR
  · apply (pointClass_eq (hp := hR.2) (hq := Edwards.add_complete
      (scalarAction_onCurve _ hp.2) (scalarAction_onCurve _ Edwards.basepoint_onCurve))).mp
    rw [pointClass_add (scalarAction_onCurve _ hp.2)
      (scalarAction_onCurve _ Edwards.basepoint_onCurve), pointClass_scalarAction _ hp.2,
      pointClass_scalarAction _ Edwards.basepoint_onCurve]
    rw [← natCast_zsmul, ← natCast_zsmul, ← na, ← nb]
    exact lR


private theorem single_scalar_loop (P : Point) (hp : OnCurveRust P) (digits : Array I8 447#usize)
    (valid : ∀ i < 447, digitBound 5 digits[i]!) (odd : Array Point 8#usize)
    (hOdd : OddTable P hp odd 8) (acc : Point) (ha : OnCurveRust acc)
    (bit : Usize) (hb : bit.val ≤ 447)
    (hAcc : rustClass acc ha = suffixValue digits bit.val • rustClass P hp) :
    ∃ R, edwards.EdwardsPoint.vartime_mul_scalar_loop digits bit odd acc = ok R ∧
      ∃ hR : OnCurveRust R, rustClass R hR = digitValue digits • rustClass P hp := by
  by_cases zero : bit = 0#usize
  · subst bit
    refine ⟨acc, ?_, ha, by simpa only [show (0#usize).val = 0 from rfl, suffix_at_zero] using hAcc⟩
    unfold edwards.EdwardsPoint.vartime_mul_scalar_loop
    apply loop_last
    rfl
  · have nn : bit.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 447 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    obtain ⟨D,eD,hD,lD⟩ := rust_edwards_double_onCurve acc ha
    obtain ⟨S,eS,hS,lS⟩ := signed_or_zero D P hD hp odd hOdd digits[j.val]!
      (valid _ jb) (by decide)
    have step : rustClass S hS = suffixValue digits j.val • rustClass P hp := by
      rw [lS, pointClass_rust_double _ _ ha hD lD, hAcc, suffix_step _ _ jb, jb₁,
        smul_smul, add_zsmul]
    obtain ⟨R,eR,hR,lR⟩ := single_scalar_loop P hp digits valid odd hOdd S hS j (by omega) step
    refine ⟨R, ?_, hR, lR⟩
    unfold edwards.EdwardsPoint.vartime_mul_scalar_loop at eR ⊢
    apply loop_next (y := (j,S)) _ eR
    simp only [edwards.EdwardsPoint.vartime_mul_scalar_loop.body, ite_eq_left (bne_iff_ne.mpr zero),
      ej, eD, index_ok digits j jb, lift, bind_ok]
    by_cases dz : (digits[j.val]! != 0#i8) = true
    · rw [ite_eq_left dz] at eS
      simp only [dz, ite_true, eS, bind_ok]
    · rw [ite_eq_right dz] at eS
      rw [ite_eq_right dz, Result.ok_injective eS]
termination_by bit.val
decreasing_by change bit.val-1 < bit.val; omega

theorem rust_edwards_vartime_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.vartime_mul_scalar P s = ok R ∧
      ∃ hR : OnCurveRust R,
        rustClass R hR = ScalarProofs.toNatRust s • rustClass P hp := by
  obtain ⟨digits,bit,eW,hb,nW,valid,tail,leading⟩ := wnaf_spec s hs 5#usize (by decide) (by decide)
  by_cases zero : bit = 0#usize
  · subst bit
    obtain ⟨I,eI,hI,lI⟩ := rust_edwards_identity_spec
    have nz : ScalarProofs.toNatRust s = 0 := by
      have := suffix_zero digits 0 0 (by omega) tail
      rw [suffix_at_zero, nW] at this
      omega
    refine ⟨I, ?_, hI, by simp [rustClass, lI, pointClass_identity, nz]⟩
    simp only [edwards.EdwardsPoint.vartime_mul_scalar, eW, bind_ok]
    exact eI
  · have nonzero : 0 < bit.val := by
      have nn : bit.val ≠ 0 := fun h => zero (UScalar.eq_of_val_eq h)
      omega
    let j := Usize.ofNatCore (bit.val-1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) bit.bv.isLt)
    have nj : j.val = bit.val-1 := rfl
    have jb : j.val < 447 := by omega
    have jb₁ : j.val+1 = bit.val := by omega
    have ej : bit - 1#usize = ok j := sub_ok _ _ (by change 1 ≤ bit.val; omega)
    let d := digits[j.val]!
    have positive : 0 < d.val := leading nonzero
    obtain ⟨parity,bound⟩ := (valid j.val jb).resolve_left (by change d.val ≠ 0; omega)
    change d.val.natAbs < 16 at bound
    change d.val.natAbs % 2 = 1 at parity
    obtain ⟨idx,ei,ni⟩ := odd_index_spec d (by omega)
    have hi : idx.val < 8 := by omega
    obtain ⟨odd,eo,ho⟩ := odd_multiples_spec P hp 8#usize (by decide)
    obtain ⟨hA,lA⟩ := ho idx.val hi
    have coeff : (2*idx.val+1 : Nat) = d.val.natAbs := by omega
    have asInt : (d.val.natAbs : Int) = d.val := by omega
    have init : rustClass odd[idx.val]! hA = suffixValue digits j.val • rustClass P hp := by
      rw [suffix_step digits j.val jb, jb₁, suffix_zero _ _ _ le_rfl tail, mul_zero, zero_add,
        lA, coeff, ← natCast_zsmul, asInt]
    obtain ⟨R,eR,hR,lR⟩ := single_scalar_loop P hp digits valid odd ho odd[idx.val]! hA j (by omega) init
    refine ⟨R, ?_, hR, ?_⟩
    · simp only [edwards.EdwardsPoint.vartime_mul_scalar, eW, bind_ok]
      change (if bit = 0#usize then _ else _) = _
      simp only [zero, ite_false, eo, ej, bind_ok, index_ok digits j jb]
      change (do let i ← edwards.odd_index d
                 let A ← Array.index_usize odd i
                 edwards.EdwardsPoint.vartime_mul_scalar_loop digits j odd A) = _
      simp only [ei, index_ok odd idx hi, eR, bind_tc_ok]
    · rwa [nW, natCast_zsmul] at lR


end Curve448Core.EdwardsProofs
