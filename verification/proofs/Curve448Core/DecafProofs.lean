import Curve448Core.EdwardsMSMProofs
import Curve448Math.Decaf

/-! Refinement of the extracted Decaf448 operations against the RFC 9496 model. -/

open Aeneas Aeneas.Std Result ControlFlow Lean.Grind
open Curve448Math (p q)
open curve448 curve448.field

namespace Curve448Core.DecafProofs

open Curve448Math
open Edwards (OnCurve ProjEq scalarAction scalarAction_onCurve)
open Decaf (DecafEq IsEven even_congr even_identity even_double even_add even_neg even_scalarAction)
open PrimeP (F d residue sqrtRatioM1 isNeg)
open FieldProofs FieldCompleteProofs EdwardsProofs FastEdwardsProofs
local notation "Point" => decaf.DecafPoint
local notation "Wire" => decaf.CompressedDecaf

set_option Elab.async false
set_option maxRecDepth 3000
set_option maxHeartbeats 350000

/-- A Rust representative of the even Edwards subgroup modulo its two-torsion. -/
def ValidDecafRust (P : decaf.DecafPoint) : Prop :=
  OnCurveRust P ∧ Curve448Math.Decaf.IsEven (toModelPoint P)

private theorem valid_of_model {P : Point} (hv : ValidPointRust P) (h : OnCurve (toModelPoint P))
    (he : IsEven (toModelPoint P)) : ValidDecafRust P :=
  ⟨onCurveRust hv h, he⟩

private theorem decaf_of_proj {P Q : Edwards.Coords} (hp : OnCurve P)
    (hq : OnCurve Q) (h : ProjEq P Q) : DecafEq P Q :=
  (Decaf.decafEq_iff_torsion hp hq).mpr (Or.inl h)

theorem rust_decaf_identity_spec :
    ∃ I, decaf.DecafPoint.IDENTITY = ok I ∧ ValidDecafRust I ∧
      toModelPoint I = Edwards.identity := by
  obtain ⟨I, ei, hi, li⟩ := rust_edwards_identity_spec
  refine ⟨I, by simp only [decaf.DecafPoint.IDENTITY, ei, bind_ok], ⟨hi, ?_⟩, li⟩
  rw [li]
  exact even_identity

private theorem generator_model :
    toModelPoint decaf.DecafPoint.GENERATOR = Decaf.generator := by
  rw [decaf.DecafPoint.GENERATOR.eq_def]
  simp only [toModelPoint, Decaf.generator, Edwards.double, Edwards.Coords.mk.injEq]
  decide +kernel

private theorem generator_valid : ValidDecafRust decaf.DecafPoint.GENERATOR := by
  apply valid_of_model
  · rw [decaf.DecafPoint.GENERATOR.eq_def]
    exact ⟨by decide, by decide, by decide⟩
  · rw [generator_model]
    exact Edwards.double_complete Edwards.basepoint_onCurve
  · rw [generator_model]
    exact even_double Edwards.basepoint_onCurve

theorem rust_decaf_add_spec (P Q : Point) (hp : ValidDecafRust P) (hq : ValidDecafRust Q) :
    ∃ R, decaf.DecafPoint.add P Q = ok R ∧ ValidDecafRust R ∧
      toModelPoint R = Edwards.add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_add_onCurve P Q hp.1 hq.1
  refine ⟨R, by simp only [decaf.DecafPoint.add, e, bind_ok], ⟨hr, ?_⟩, lr⟩
  rw [lr]
  exact even_add hp.1.2 hq.1.2 hp.2 hq.2

theorem rust_decaf_add_trait_spec (P Q : Point) (hp : ValidDecafRust P) (hq : ValidDecafRust Q) :
    ∃ R, decaf.DecafPoint.Insts.CoreOpsArithAddDecafPointDecafPoint.add P Q = ok R ∧
      ValidDecafRust R ∧ toModelPoint R = Edwards.add (toModelPoint P) (toModelPoint Q) :=
  rust_decaf_add_spec P Q hp hq

theorem rust_decaf_sub_spec (P Q : Point) (hp : ValidDecafRust P) (hq : ValidDecafRust Q) :
    ∃ R, decaf.DecafPoint.sub P Q = ok R ∧ ValidDecafRust R ∧
      toModelPoint R = Edwards.add (toModelPoint P) (Edwards.neg (toModelPoint Q)) := by
  obtain ⟨R, e, hv, lr⟩ := rust_edwards_sub_spec P Q hp.1.1 hq.1.1
  have hn := Edwards.neg_onCurve hq.1.2
  refine ⟨R, by simp only [decaf.DecafPoint.sub, e, bind_ok], valid_of_model hv ?_ ?_, lr⟩
  · rw [lr]
    exact Edwards.add_complete hp.1.2 hn
  · rw [lr]
    exact even_add hp.1.2 hn hp.2 (even_neg hq.2)

theorem rust_decaf_double_spec (P : Point) (hp : ValidDecafRust P) :
    ∃ R, decaf.DecafPoint.double P = ok R ∧ ValidDecafRust R ∧
      toModelPoint R = Edwards.double (toModelPoint P) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_double_onCurve P hp.1
  refine ⟨R, by simp only [decaf.DecafPoint.double, e, bind_ok], ⟨hr, ?_⟩, lr⟩
  rw [lr]
  exact even_double hp.1.2

theorem rust_decaf_neg_spec (P : Point) (hp : ValidDecafRust P) :
    ∃ R, decaf.DecafPoint.neg P = ok R ∧ ValidDecafRust R ∧
      toModelPoint R = Edwards.neg (toModelPoint P) := by
  obtain ⟨R, e, hv, lr⟩ := rust_edwards_neg_spec P hp.1.1
  refine ⟨R, by simp only [decaf.DecafPoint.neg, e, bind_ok], valid_of_model hv ?_ ?_, lr⟩
  · rw [lr]
    exact Edwards.neg_onCurve hp.1.2
  · rw [lr]
    exact even_neg hp.2

theorem rust_decaf_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : ValidDecafRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, decaf.DecafPoint.mul_scalar P s = ok R ∧ ValidDecafRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨R, e, hr, lr⟩ := rust_edwards_mul_scalar_spec P s hp.1 hs
  have hc := scalarAction_onCurve (ScalarProofs.toNatRust s) hp.1.2
  exact ⟨R, by simp only [decaf.DecafPoint.mul_scalar, e, bind_ok],
    ⟨hr, (even_congr hr.2 hc (decaf_of_proj hr.2 hc lr)).mpr (even_scalarAction _ hp.1.2 hp.2)⟩, lr⟩

theorem rust_decaf_mul_base_spec (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, decaf.DecafPoint.mul_base s = ok R ∧ ValidDecafRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) Decaf.generator) := by
  obtain ⟨P, eP, hP, lP⟩ := rust_edwards_mul_base_spec s hs
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_double_onCurve P hP
  refine ⟨R, by simp only [decaf.DecafPoint.mul_base, eP, eR, bind_ok],
    ⟨hR, lR ▸ even_double hP.2⟩, ?_⟩
  let n := ScalarProofs.toNatRust s
  let B := Edwards.basepoint
  have hB := Edwards.basepoint_onCurve
  have hN := scalarAction_onCurve n hB
  have hG := Edwards.double_complete hB
  apply (pointClass_eq (hp := hR.2) (hq := scalarAction_onCurve n hG)).mp
  rw [pointClass_eq_of_eq lR hR.2 (Edwards.double_complete hP.2), pointClass_double hP.2,
    (pointClass_eq (hp := hP.2) (hq := hN)).mpr lP, pointClass_scalarAction n hB,
    pointClass_scalarAction n hG]
  change _ = n • pointClass (Edwards.double B) hG
  rw [pointClass_double hB, smul_smul, smul_smul, Nat.mul_comm 2 n]

theorem rust_decaf_vartime_double_scalar_mul_basepoint_spec
    (a : scalar.Scalar) (P : Point) (b : scalar.Scalar) (hp : ValidDecafRust P)
    (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, decaf.DecafPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ ValidDecafRust R ∧
      ProjEq (toModelPoint R)
        (Edwards.add (scalarAction (ScalarProofs.toNatRust a) (toModelPoint P))
          (scalarAction (ScalarProofs.toNatRust b) Decaf.generator)) := by
  obtain ⟨s, es, vs, ns⟩ := ScalarProofs.rust_scalar_add_spec hb hb
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_vartime_double_scalar_mul_basepoint_spec a P s hp.1 ha vs
  let m := ScalarProofs.toNatRust a
  let n := ScalarProofs.toNatRust b
  let A := scalarAction m (toModelPoint P)
  let B := Edwards.basepoint
  let G := Decaf.generator
  have hA := scalarAction_onCurve m hp.1.2
  have hB := Edwards.basepoint_onCurve
  have hG := Edwards.double_complete hB
  have hsB := scalarAction_onCurve (ScalarProofs.toNatRust s) hB
  have hnG := scalarAction_onCurve n hG
  have power : ProjEq (scalarAction (ScalarProofs.toNatRust s) B) (scalarAction n G) := by
    apply (pointClass_eq (hp := hsB) (hq := hnG)).mp
    have reduced := (pointClass_eq
      (hp := scalarAction_onCurve ((n+n)%q) hB) (hq := scalarAction_onCurve (n+n) hB)).mpr
      (Edwards.basepoint_reduce (n+n))
    rw [pointClass_scalarAction _ hB, pointClass_scalarAction _ hB] at reduced
    rw [pointClass_scalarAction _ hB, pointClass_scalarAction n hG, ns, reduced]
    change _ = n • FastEdwardsProofs.pointClass (Edwards.double B) hG
    rw [pointClass_double hB, smul_smul, Nat.mul_comm n 2, two_mul]
  have goalCurve := Edwards.add_complete hA hnG
  have related := Edwards.projEq_trans (Edwards.add_complete hA hsB) lR
    (Edwards.add_projEq_compat hA hA hsB hnG (Edwards.projEq_refl _) power)
  have hEven := even_add hA hnG (even_scalarAction m hp.1.2 hp.2)
    (even_scalarAction n hG (even_double hB))
  exact ⟨R, by simp only [decaf.DecafPoint.vartime_double_scalar_mul_basepoint,
      Shared1Scalar.Insts.CoreOpsArithAddShared0ScalarScalar.add, es, eR, bind_ok],
    ⟨hR, (even_congr hR.2 goalCurve (decaf_of_proj hR.2 goalCurve related)).mpr hEven⟩, related⟩

private instance decafEqDecidable (P Q : Edwards.Coords) : Decidable (DecafEq P Q) := by
  unfold DecafEq
  infer_instance

theorem rust_decaf_ct_eq_spec (P Q : Point) (hp : ValidDecafRust P) (hq : ValidDecafRust Q) :
    decaf.DecafPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if DecafEq (toModelPoint P) (toModelPoint Q) then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, nx⟩ := rust_mul_spec P.x Q.y hp.1.1.1 hq.1.1.2.1
  obtain ⟨y, ey, hy, ny⟩ := rust_mul_spec P.y Q.x hp.1.1.2.1 hq.1.1.1
  simp only [decaf.DecafPoint.Insts.SubtleConstantTimeEq.ct_eq, rust_mul_trait, ex, ey,
    bind_ok, rust_ct_eq_spec x y hx hy]
  rw [nx, ny]
  rfl

private theorem select_point (P Q : Point) (hp : ValidPointRust P) (hq : ValidPointRust Q)
    (c : Bool) :
    decaf.DecafPoint.Insts.SubtleConditionallySelectable.conditional_select P Q (choiceByte c) =
      ok (if c then Q else P) := by
  cases c
  · obtain ⟨R, e, _, h, _⟩ := rust_edwards_conditional_select_spec P Q 0#u8 hp hq
    simp only [decaf.DecafPoint.Insts.SubtleConditionallySelectable.conditional_select,
      choiceByte, Bool.false_eq_true, ite_false, e, bind_ok, h rfl]
  · obtain ⟨R, e, _, _, h⟩ := rust_edwards_conditional_select_spec P Q 1#u8 hp hq
    simp only [decaf.DecafPoint.Insts.SubtleConditionallySelectable.conditional_select,
      choiceByte, ite_true, e, bind_ok, h rfl]

theorem rust_decaf_conditional_select_spec (P Q : Point) (choice : U8)
    (hp : ValidDecafRust P) (hq : ValidDecafRust Q) (hc : choice = 0#u8 ∨ choice = 1#u8) :
    decaf.DecafPoint.Insts.SubtleConditionallySelectable.conditional_select P Q choice =
      ok (if choice = 1#u8 then Q else P) := by
  rcases hc with rfl | rfl
  · simpa only [choiceByte, Bool.false_eq_true, ite_false, show (0#u8 : U8) ≠ 1#u8 by decide]
      using select_point P Q hp.1.1 hq.1.1 false
  · simpa only [choiceByte, ite_true] using select_point P Q hp.1.1 hq.1.1 true

theorem rust_compressed_decaf_ct_eq_spec (a b : Wire) :
    decaf.CompressedDecaf.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp only [decaf.CompressedDecaf.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok]
  exact array_ct_eq_spec _ byte_ct_eq a b

private theorem byte_select (a b : U8) (choice : Bool) :
    _root_.U8.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte choice) =
      ok (if choice then b else a) := by
  cases choice
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change (a.bv ^^^ (0#8 &&& (a.bv ^^^ b.bv))) = a.bv
    rw [BitVec.zero_and, BitVec.xor_zero]
  · apply congrArg ok
    apply UScalar.eq_of_val_eq
    apply congrArg BitVec.toNat
    change (a.bv ^^^ (BitVec.allOnes 8 &&& (a.bv ^^^ b.bv))) = b.bv
    rw [BitVec.allOnes_and, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

private theorem select_compressed (a b : Wire) (c : Bool) :
    decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte c) =
      ok (if c then b else a) := by
  let target := if c then b else a
  let body (s : Wire × Wire × Wire × Usize) :=
    decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      (choiceByte c) s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i))
    (fun k => target[k]!)
    (fun out i hi => by
      obtain ⟨j, ej, hj⟩ := next_byte_index i (by change i.val < 56 at hi; omega)
      have eb := byte_select a[i.val]! b[i.val]! c
      have et : (if c then b[i.val]! else a[i.val]!) = target[i.val]! := by
        cases c <;> rfl
      exact ⟨j, hj, by
        simp only [body,
          decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 56#usize from hi, ite_true, index_ok a i hi, index_ok b i hi,
          eb, et, bind_ok, update_ok out i _ hi, ej]⟩)
    (fun out i hi => by
      simp only [body,
        decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        show ¬ i < 56#usize from Nat.not_lt.mpr hi, ite_false])
    (Array.repeat 56#usize 0#u8) 0#usize (by decide) (by simp)
  have eq : r = target := array_ext_of_reads hr
  simp only [decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select,
    decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select_loop]
  change Std.bind (loop body (a, b, Array.repeat 56#usize 0#u8, 0#usize)) _ = _
  rw [er, bind_ok, eq]

theorem rust_compressed_decaf_conditional_select_spec (a b : Wire) (choice : U8)
    (hc : choice = 0#u8 ∨ choice = 1#u8) :
    decaf.CompressedDecaf.Insts.SubtleConditionallySelectable.conditional_select a b choice =
      ok (if choice = 1#u8 then b else a) := by
  rcases hc with rfl | rfl
  · simpa only [choiceByte, Bool.false_eq_true, ite_false, show (0#u8 : U8) ≠ 1#u8 by decide]
      using select_compressed a b false
  · simpa only [choiceByte, ite_true] using select_compressed a b true

private theorem bytes56_injective : Function.Injective toByteVector := by
  intro a b h
  apply array_ext_of_reads
  intro k hk
  change k < 56 at hk
  apply UScalar.eq_of_val_eq
  have eq := congrArg (fun v : Vector UInt8 56 => v[k]) h
  rw [vector_byte a k hk, vector_byte b k hk] at eq
  exact congrArg UInt8.toNat eq

private theorem one_minus_d : decaf.ONE_MINUS_D = ok 39082#u32 := by
  rw [decaf.ONE_MINUS_D.eq_def, decaf.MINUS_D.eq_def]
  rfl

private theorem one_minus_two_d : decaf.ONE_MINUS_TWO_D = ok 78163#u32 := by
  have mul : 2#u32 * 39081#u32 = ok 78162#u32 := mul_ok _ _ (by decide)
  rw [decaf.ONE_MINUS_TWO_D.eq_def, decaf.MINUS_D.eq_def, mul, bind_ok]
  rfl

private theorem four_minus_d : 4#u32 * decaf.MINUS_D = ok 156324#u32 := by
  rw [decaf.MINUS_D.eq_def]
  rfl

private theorem sqrt_minus_d_field : toField decaf.SQRT_MINUS_D = Decaf.sqrtMinusD := by
  rw [decaf.SQRT_MINUS_D.eq_def]
  rfl

private theorem invsqrt_minus_d_field : toField decaf.INVSQRT_MINUS_D = Decaf.invSqrtMinusD := by
  rw [decaf.INVSQRT_MINUS_D.eq_def]
  rfl

private theorem sqrt_minus_d_valid : FieldProofs.ValidRust decaf.SQRT_MINUS_D := by
  rw [decaf.SQRT_MINUS_D.eq_def]
  decide

private theorem invsqrt_minus_d_valid : FieldProofs.ValidRust decaf.INVSQRT_MINUS_D := by
  rw [decaf.INVSQRT_MINUS_D.eq_def]
  decide

attribute [local irreducible] sqrtRatioM1 Decaf.encode Decaf.decode

private theorem ratio_field (u v : FieldElement) (hu : FieldProofs.ValidRust u)
    (hv : FieldProofs.ValidRust v) :
    ∃ r, FieldElement.sqrt_ratio_m1 u v =
      ok (choiceByte (sqrtRatioM1 (toField u) (toField v)).1, r) ∧
      FieldProofs.ValidRust r ∧ toField r = (sqrtRatioM1 (toField u) (toField v)).2 := by
  obtain ⟨c, r, er, hr, e, bits⟩ := rust_sqrt_ratio_m1_spec u v hu hv
  have hc : c = choiceByte (sqrtRatioM1 (toField u) (toField v)).1 :=
    (choiceByte_beq c bits).symm.trans (congrArg choiceByte (congrArg Prod.fst e))
  refine ⟨r, ?_, hr, congrArg Prod.snd e⟩
  rw [← hc]
  exact er

private theorem compress_matches (P : Point) (hp : ValidPointRust P) :
    ∃ bs, decaf.DecafPoint.compress P = ok bs ∧
      toByteVector bs = Decaf.encode (toModelPoint P) := by
  obtain ⟨x, y, z, t, ee, hx, _, hz, ht, le⟩ := rust_edwards_to_extended_spec P hp
  obtain ⟨a, ea, ha, la⟩ := rust_add_spec x t hx ht
  obtain ⟨b, eb, hb, lb⟩ := rust_sub_spec x t hx ht
  obtain ⟨u, eu, hu, lu⟩ := rust_mul_spec a b ha hb
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨xx, exx, hxx, lxx⟩ := rust_square_spec x hx
  obtain ⟨v, ev, hv, lv⟩ := rust_mul_spec u xx hu hxx
  obtain ⟨den, ed, hd, ld⟩ := rust_mul_small_spec v hv 39082#u32
  obtain ⟨r, er, hr, lr⟩ := ratio_field o den ho hd
  obtain ⟨ru, eru, hru, lru⟩ := rust_mul_spec r u hr hu
  obtain ⟨rk, erk, hrk, lrk⟩ := rust_mul_spec ru decaf.SQRT_MINUS_D hru sqrt_minus_d_valid
  obtain ⟨a', ea', ha', la'⟩ := rust_ct_abs_spec rk hrk
  obtain ⟨b', eb', hb', lb'⟩ := rust_mul_spec decaf.INVSQRT_MINUS_D a' invsqrt_minus_d_valid ha'
  obtain ⟨c', ec', hc', lc'⟩ := rust_mul_spec b' z hb' hz
  obtain ⟨w, ew, hw, lw⟩ := rust_sub_spec c' t hc' ht
  obtain ⟨rx, erx, hrx, lrx⟩ := rust_mul_spec r x hr hx
  obtain ⟨rxw, erxw, hrxw, lrxw⟩ := rust_mul_spec rx w hrx hw
  obtain ⟨s', es', hs', ls'⟩ := rust_mul_small_spec rxw hrxw 39082#u32
  obtain ⟨s, es, hs, ls⟩ := rust_ct_abs_spec s' hs'
  obtain ⟨bs, ebs, lbs⟩ := rust_to_bytes_spec s hs
  refine ⟨bs, ?_, ?_⟩
  · rw [decaf.DecafPoint.compress, ee, bind_ok]
    change Std.bind (FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add x t) _ = _
    simp only [rust_add_trait, rust_sub_trait, rust_mul_trait, ea, eb, eu, eo, exx,
      ev, one_minus_d, ed, er, bind_ok]
    change Std.bind (FieldElement.mul r u) _ = _
    simp only [eru, erk, ea', eb', ec', ew, erx, erxw, es', es, ebs, bind_ok]
  · have bytes : toByteVector bs = toLEBytes 56 (toField s).val := by
      rw [← lbs, ← leBytes_toByteVector, toLEBytes_leBytes]
    have lx' := congrArg Prod.fst le
    have lz' := congrArg (fun t => t.2.2.1) le
    have lt' := congrArg (fun t => t.2.2.2) le
    change toField x = _ at lx'
    change toField z = _ at lz'
    change toField t = _ at lt'
    rw [bytes]
    unfold Decaf.encode
    simp only [ls, ls', lrxw, lrx, lw, lc', lb', la', lrk, lru, lr, ld, lv, lu, la, lb,
      lxx, lo, sqrt_minus_d_field, invsqrt_minus_d_field, lx', lz', lt']
    rfl

theorem rust_decaf_compress_spec (P : Point) (hp : ValidDecafRust P) :
    ∃ bs, decaf.DecafPoint.compress P = ok bs ∧ toByteVector bs = Decaf.encode (toModelPoint P) ∧
      ∀ Q : Point, ValidDecafRust Q → DecafEq (toModelPoint P) (toModelPoint Q) →
        decaf.DecafPoint.compress P = decaf.DecafPoint.compress Q := by
  obtain ⟨bs, e, l⟩ := compress_matches P hp.1.1
  refine ⟨bs, e, l, ?_⟩
  intro Q hq he
  obtain ⟨out, eo, lo⟩ := compress_matches Q hq.1.1
  rw [e, eo, bytes56_injective (l.trans ((Decaf.encode_decafEq_invariant hp.1.2 hq.1.2 he).trans lo.symm))]

private theorem negative_flag (s : FieldElement) (hs : FieldProofs.ValidRust s) :
    FieldElement.is_negative s = ok (choiceByte (isNeg (toField s))) := by
  simpa only [isNeg, choiceByte, beq_iff_eq] using rust_is_negative_spec s hs

private theorem decompress_matches (bs : Wire) :
    ∃ out flag, decaf.CompressedDecaf.decompress bs = ok ⟨out, flag⟩ ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧
      (if flag = 1#u8 then some (toModelPoint out) else none) = Decaf.decode (toByteVector bs) ∧
      ValidPointRust out ∧
      (flag = 0#u8 → decaf.DecafPoint.IDENTITY = ok out ∧ ValidDecafRust out) := by
  obtain ⟨raw, eraw, hraw, lraw⟩ := canonical_field_decode bs
  let canon := decide (FieldProofs.bytesToNat bs < p)
  let s := if canon then raw else FieldElement.ZERO
  have hs : FieldProofs.ValidRust s := by
    cases h : canon <;> simp only [s, h, Bool.false_eq_true, ite_false, ite_true]
    · exact rust_zero_valid
    · exact hraw
  obtain ⟨ss, ess, hss, lss⟩ := rust_square_spec s hs
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨u, eu, hu, lu⟩ := rust_add_spec o ss ho hss
  obtain ⟨uu, euu, huu, luu⟩ := rust_square_spec u hu
  obtain ⟨ds, eds, hds, lds⟩ := rust_mul_small_spec ss hss 156324#u32
  obtain ⟨v, ev, hv, lv⟩ := rust_add_spec uu ds huu hds
  obtain ⟨den, eden, hden, lden⟩ := rust_mul_spec v uu hv huu
  obtain ⟨r, er, hr, lr⟩ := ratio_field o den ho hden
  obtain ⟨a, ea, ha, la⟩ := rust_mul_small_spec s hs 2#u32
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec a r ha hr
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec b u hb hu
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_spec c decaf.SQRT_MINUS_D hc sqrt_minus_d_valid
  obtain ⟨w, ew, hw, lw⟩ := rust_ct_abs_spec d hd
  obtain ⟨wr, ewr, hwr, lwr⟩ := rust_mul_spec w r hw hr
  obtain ⟨wrv, ewrv, hwrv, lwrv⟩ := rust_mul_spec wr v hwr hv
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec wrv decaf.INVSQRT_MINUS_D hwrv invsqrt_minus_d_valid
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec o ss ho hss
  obtain ⟨fr, efr, hfr, lfr⟩ := rust_mul_spec f r hf hr
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec fr u hfr hu
  obtain ⟨t, et, _, _⟩ := rust_mul_spec x y hx hy
  let P : Point := ⟨x, y, o⟩
  have hP := (rust_edwards_from_extended_spec x y o t).2.2 hx hy ho
  let square := (sqrtRatioM1 (toField o) (toField den)).1
  let accept := canon && !isNeg (toField s) && square
  obtain ⟨I, ei, hi, _⟩ := rust_decaf_identity_spec
  let out := if accept then P else I
  let opt : subtle.CtOption Point := ⟨out, choiceByte accept⟩
  have call : decaf.CompressedDecaf.decompress bs = ok opt := by
    have unwrap : subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable
          ⟨raw, choiceByte canon⟩ FieldElement.ZERO = ok s :=
      unwrap_field_bit raw hraw canon
    have select := select_point I P hi.1.1 hP accept
    rw [decaf.CompressedDecaf.decompress, eraw, bind_ok, subtle.CtOption.is_some, bind_ok,
      unwrap, bind_ok]
    simp only [ess, eo, rust_add_trait, eu, euu, four_minus_d, eds, ev, rust_mul_trait, eden, er, bind_ok]
    change Std.bind (FieldElement.mul_small s 2#u32) _ = _
    simp only [ea, eb, ec, ed, ew, ewr, ewrv, ex, rust_sub_trait, ef, efr, ey, et,
      (rust_edwards_from_extended_spec x y o t).1, negative_flag s hs,
      subtle.Choice.Insts.CoreOpsBitNotChoice.not, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand,
      choiceByte_not, choiceByte_and, ei, bind_ok]
    change Std.bind
      (decaf.DecafPoint.Insts.SubtleConditionallySelectable.conditional_select I P (choiceByte accept)) _ = _
    rw [select, bind_ok]
    rfl
  have pointEq : (if choiceByte accept = 1#u8 then some (toModelPoint out) else none) =
      Decaf.decode (toByteVector bs) := by
    let n := FieldProofs.bytesToNat bs
    let sF := residue n
    let uF := 1 + sF^2
    let vF := uF^2 + 156324*sF^2
    let rootF := sqrtRatioM1 1 (vF*uF^2)
    let P₀ := Edwards.affine
      (PrimeP.abs (2*sF*rootF.2*uF*Decaf.sqrtMinusD)*rootF.2*vF*Decaf.invSqrtMinusD)
      ((1-sF^2)*rootF.2*uF)
    have decode : Decaf.decode (toByteVector bs) =
        (if n < p ∧ isNeg sF = false ∧ rootF.1 = true then some P₀ else none) := by
      simp only [Decaf.decode, leBytes_toByteVector]
      rfl
    rw [decode]
    by_cases h : n < p
    · have hc : canon = true := decide_eq_true h
      have ls : toField s = sF := by simp only [s, hc, ite_true, lraw, sF, n]
      have hu' : toField u = uF := by rw [lu, lo, lss, ls]
      have hv' : toField v = vF := by
        rw [lv, luu, lds, lss, ls, hu',
          show residue (156324#u32).val = (156324 : F) from rfl,
          Lean.Grind.CommSemiring.mul_comm (sF^2)]
      have hroot : sqrtRatioM1 (toField o) (toField den) = rootF := by
        rw [lo, lden, hv', luu, hu']
      have hmul : toField a = 2*sF := by
        rw [la, ls, show residue (2#u32).val = (2 : F) from rfl, Lean.Grind.CommSemiring.mul_comm]
      have hroot' : sqrtRatioM1 1 (toField den) = rootF := by simpa only [lo] using hroot
      have point : toModelPoint P = P₀ := by
        simp only [P, P₀, toModelPoint, Edwards.affine, lx, lwrv, lwr, lw, ld, lc, lb, ly, lfr, lf, lr,
          lss, lo, ls, hroot', hu', hv', hmul, sqrt_minus_d_field, invsqrt_minus_d_field]
      have flag : accept = true ↔ n < p ∧ isNeg sF = false ∧ rootF.1 = true := by
        simp only [accept, hc, Bool.true_and, h, true_and, ls, square, hroot, Bool.and_eq_true, Bool.not_eq_true']
      simp only [choiceByte_one]
      split
      · rename_i accepted
        rw [ite_eq_left (flag.mp accepted), show out = P from ite_eq_left accepted, point]
      · rename_i rejected
        rw [ite_eq_right (fun e => rejected (flag.mpr e))]
    · have hc : canon = false := decide_eq_false h
      simp only [choiceByte_one, accept, hc, Bool.false_and, Bool.false_eq_true, ite_false, h, false_and]
  have valid : ValidPointRust out := by
    by_cases h : accept = true
    · rw [show out = P from ite_eq_left h]
      exact hP
    · rw [show out = I from ite_eq_right h]
      exact hi.1.1
  have rejected : choiceByte accept = 0#u8 →
      decaf.DecafPoint.IDENTITY = ok out ∧ ValidDecafRust out := by
    intro h
    have hn : accept ≠ true := fun he => (by decide : (0#u8 : U8) ≠ 1#u8) (h.symm.trans ((choiceByte_one accept).mpr he))
    rw [show out = I from ite_eq_right hn]
    exact ⟨ei, hi⟩
  exact ⟨out, choiceByte accept, call, choiceByte_bit accept, pointEq, valid, rejected⟩

/-- Every wire string produces a checked result. Accepted strings re-encode to the
same bytes, and rejected strings carry the Rust identity. -/
theorem rust_decaf_decompress_spec (bs : Array U8 56#usize) :
    ∃ opt, decaf.CompressedDecaf.decompress bs = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        Decaf.decode (toByteVector bs) ∧
      (opt.flag = 1#u8 ↔ (Decaf.decode (toByteVector bs)).isSome = true) ∧
      (opt.flag = 1#u8 → FieldCompleteProofs.bytesToNat bs < p ∧ FieldCompleteProofs.bytesToNat bs % 2 = 0 ∧
        ValidDecafRust opt.value ∧ decaf.DecafPoint.compress opt.value = ok bs) ∧
      (opt.flag = 0#u8 → decaf.DecafPoint.IDENTITY = ok opt.value ∧ ValidDecafRust opt.value) := by
  obtain ⟨P, flag, e, bit, model, hv, rejected⟩ := decompress_matches bs
  refine ⟨⟨P, flag⟩, e, bit, model, ?_, ?_, rejected⟩
  · rw [← model]
    by_cases h : flag = 1#u8 <;> simp [h]
  · intro h
    change flag = 1#u8 at h
    have accepted : Decaf.decode (toByteVector bs) = some (toModelPoint P) := by
      simpa only [h, ite_true] using model.symm
    have can : FieldProofs.bytesToNat bs < p ∧ isNeg (residue (FieldProofs.bytesToNat bs)) = false := by
      simp only [Decaf.decode] at accepted
      split at accepted
      · rename_i good
        rw [leBytes_toByteVector] at good
        exact ⟨good.1, good.2.1⟩
      · contradiction
    have sign := PrimeP.isNeg_false.mp can.2
    change (FieldProofs.bytesToNat bs % p) % 2 = 0 at sign
    rw [Nat.mod_eq_of_lt can.1] at sign
    have valid := valid_of_model hv (Decaf.decode_onCurve accepted) (Decaf.decode_isEven accepted)
    obtain ⟨out, eout, lout, _⟩ := rust_decaf_compress_spec P valid
    have eq : out = bs := bytes56_injective (lout.trans (Decaf.encode_decode accepted))
    exact ⟨can.1, sign, valid, eq ▸ eout⟩

theorem rust_decaf_compress_decompress_roundtrip (P : Point) (hp : ValidDecafRust P) :
    ∃ bs opt, decaf.DecafPoint.compress P = ok bs ∧ decaf.CompressedDecaf.decompress bs = ok opt ∧
      opt.flag = 1#u8 ∧ DecafEq (toModelPoint opt.value) (toModelPoint P) := by
  obtain ⟨bs, eb, lb, _⟩ := rust_decaf_compress_spec P hp
  obtain ⟨Q, hq, eq⟩ := Decaf.decode_encode hp.1.2 hp.2
  have decodes : Decaf.decode (toByteVector bs) = some Q := (congrArg Decaf.decode lb).trans hq
  obtain ⟨opt, e, _, l, flag, _⟩ := rust_decaf_decompress_spec bs
  have hflag : opt.flag = 1#u8 := flag.mpr (by rw [decodes]; rfl)
  have hmodel : toModelPoint opt.value = Q := by
    simpa only [hflag, ite_true, decodes, Option.some.injEq] using l
  refine ⟨bs, opt, eb, e, hflag, ?_⟩
  rw [hmodel]
  exact eq

private theorem minus_one_field :
    ∃ r, FieldElement.MINUS_ONE = ok r ∧
      FieldProofs.ValidRust r ∧ toField r = (-1 : F) := by
  let r : FieldElement := Array.make 8#usize
    [72057594037927934#u64, 72057594037927935#u64, 72057594037927935#u64,
     72057594037927935#u64, 72057594037927934#u64, 72057594037927935#u64,
     72057594037927935#u64, 72057594037927935#u64]
  have lr : toField r = (-1 : F) := by decide +kernel
  refine ⟨r, ?_, ?_, lr⟩
  · rw [FieldElement.MINUS_ONE.eq_def, mask_ok, bind_ok]
    simp only [show 72057594037927935#u64 - 1#u64 = ok 72057594037927934#u64 from rfl, bind_ok, r]
  · decide

private theorem from_u64_map_constant :
    ∃ r, FieldElement.from_u64 (core.convert.num.FromU64U32.from 78163#u32) = ok r ∧
      FieldProofs.ValidRust r ∧ toField r = (78163 : F) := by
  obtain ⟨r, er, hr, nr⟩ := rust_from_u64_spec 78163#u64
  exact ⟨r, er, hr, by rw [toField, nr]; rfl⟩

private theorem toField_ite (a b : FieldElement) (c : Bool) :
    toField (if c then a else b) = if c then toField a else toField b := by
  cases c <;> rfl

theorem rust_decaf_map_spec (bs : Array U8 56#usize) :
    ∃ P, decaf.DecafPoint.map bs = ok P ∧ ValidDecafRust P ∧
      toModelPoint P = Decaf.map (residue (leBytes (toByteVector bs))) := by
  obtain ⟨t, et, ht, lt⟩ := rust_from_bytes_mod_p_spec bs
  obtain ⟨tt, ett, htt, ltt⟩ := rust_square_spec t ht
  obtain ⟨r, er, hr, lr⟩ := rust_neg_spec tt htt
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨rp, erp, hrp, lrp⟩ := rust_add_spec r o hr ho
  obtain ⟨rm, erm, hrm, lrm⟩ := rust_sub_spec r o hr ho
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_small_spec rm hrm decaf.MINUS_D
  obtain ⟨u, eu, hu, lu⟩ := rust_neg_spec d hd
  obtain ⟨up, eup, hup, lup⟩ := rust_add_spec u o hu ho
  obtain ⟨um, eum, hum, lum⟩ := rust_sub_spec u r hu hr
  obtain ⟨v, ev, hv, lv⟩ := rust_mul_spec up um hup hum
  obtain ⟨k, ek, hk, lk⟩ := from_u64_map_constant
  obtain ⟨den, eden, hden, lden⟩ := rust_mul_spec rp v hrp hv
  obtain ⟨root, eroot, hroot, lroot⟩ := ratio_field k den hk hden
  obtain ⟨tr, etr, htr, ltr⟩ := rust_mul_spec t root ht hroot
  obtain ⟨m, em, hm, lm⟩ := minus_one_field
  let square := (sqrtRatioM1 (toField k) (toField den)).1
  let v' := if square then root else tr
  let sign := if square then o else m
  have ev' : FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      tr root (choiceByte square) = ok v' := select_field_bit tr root htr hroot square
  have esign : FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      m o (choiceByte square) = ok sign := select_field_bit m o hm ho square
  have hv' : FieldProofs.ValidRust v' := by cases h : square <;> simp [v', h, htr, hroot]
  have hsign : FieldProofs.ValidRust sign := by cases h : square <;> simp [sign, h, hm, ho]
  obtain ⟨s, es, hs, ls⟩ := rust_mul_spec v' rp hv' hrp
  obtain ⟨ss, ess, hss, lss⟩ := rust_square_spec s hs
  obtain ⟨a, ea, ha, la⟩ := rust_ct_abs_spec s hs
  obtain ⟨w0, ew0, hw0, lw0⟩ := rust_mul_small_spec a ha 2#u32
  obtain ⟨w1, ew1, hw1, lw1⟩ := rust_add_spec ss o hss ho
  obtain ⟨w2, ew2, hw2, lw2⟩ := rust_sub_spec ss o hss ho
  obtain ⟨b, eb, hb, lb⟩ := rust_mul_spec v' s hv' hs
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec b rm hb hrm
  obtain ⟨f, ef, hf, lf⟩ := rust_mul_small_spec c hc 78163#u32
  obtain ⟨w3, ew3, hw3, lw3⟩ := rust_add_spec f sign hf hsign
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec w0 w3 hw0 hw3
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec w2 w1 hw2 hw1
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec w1 w3 hw1 hw3
  obtain ⟨w, ew, _, _⟩ := rust_mul_spec w0 w2 hw0 hw2
  let P : Point := ⟨x, y, z⟩
  have model : toModelPoint P = Decaf.map (residue (leBytes (toByteVector bs))) := by
    have lt' : toField t = residue (leBytes (toByteVector bs)) := by
      rw [toField, lt, leBytes_toByteVector]
    unfold Decaf.map
    let rF := -(toField t)^2
    have rv : toField r = rF := by rw [lr, ltt]
    have rpF : toField rp = rF + 1 := by rw [lrp, rv, lo]
    have rmF : toField rm = rF - 1 := by rw [lrm, rv, lo]
    have uv : toField u = PrimeP.d*(rF-1) := by
      have small : residue decaf.MINUS_D.val = (39081 : F) := by rw [decaf.MINUS_D.eq_def]; rfl
      rw [lu, ld, rmF, small]
      unfold PrimeP.d
      clear * - rF
      grobner
    have denF : toField den = (rF+1)*((PrimeP.d*(rF-1)+1)*(PrimeP.d*(rF-1)-rF)) := by
      rw [lden, rpF, lv, lup, lum, uv, lo, rv]
    rw [← lt']
    simp only [P, toModelPoint, lx, ly, lz, lw0, lw1, lw2, lw3, lf, lc, lb, la, lss, ls,
      v', sign, toField_ite, square, ltr, lroot, lk, denF, rpF, rmF, lo, lm,
      show residue (78163#u32).val = (78163 : F) from rfl,
      show residue (2#u32).val = (2 : F) from rfl,
      Lean.Grind.CommSemiring.mul_comm _ (2 : F)]
    rfl
  have valid := (rust_edwards_from_extended_spec x y z w).2.2 hx hy hz
  refine ⟨P, ?_, valid_of_model valid ?_ ?_, model⟩
  · simp only [decaf.DecafPoint.map, et, bind_ok, ett, rust_neg_trait, er, eo, rust_add_trait,
      erp, rust_sub_trait, erm, ed, eu, eup, eum, rust_mul_trait, ev, one_minus_two_d, lift,
      ek, eden, eroot]
    change Std.bind (FieldElement.mul t root) _ = _
    rw [etr, bind_ok]
    change Std.bind (FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      tr root (choiceByte square)) _ = _
    rw [ev', bind_ok, em, bind_ok]
    change Std.bind (FieldElement.Insts.SubtleConditionallySelectable.conditional_select
      m o (choiceByte square)) _ = _
    rw [esign, bind_ok]
    simp only [es, ess, ea, ew0, ew1, ew2, eb, ec, ef, ew3, ex, ey, ez, ew, bind_ok,
      (rust_edwards_from_extended_spec x y z w).1, P]
  · rw [model]
    exact Decaf.map_onCurve _
  · rw [model]
    exact Decaf.map_isEven _

private theorem uniform_split_loop (bs : Array U8 112#usize) (first second : Wire)
    (i : Usize) (hi : i.val ≤ 56)
    (h₁ : ∀ k < i.val, first[k]! = bs[k]!)
    (h₂ : ∀ k < i.val, second[k]! = bs[56 + k]!) :
    ∃ a b, decaf.DecafPoint.from_uniform_bytes_loop bs first second i = ok (a, b) ∧
      (∀ k < 56, a[k]! = bs[k]!) ∧ (∀ k < 56, b[k]! = bs[56 + k]!) := by
  by_cases h : i.val < 56
  · obtain ⟨j, ej, hj⟩ := next_byte_index i (by omega)
    let offset := Usize.ofNat (56 + i.val)
      (Nat.le_trans (by omega : 56 + i.val ≤ 112) (by decide))
    have eoffset : 56#usize + i = ok offset := next_index _ _ _
    have hfirst : ∀ k < j.val, (first.set i bs[i.val]!)[k]! = bs[k]! := by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by change k < 56; omega), eq]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact h₁ k (by omega)
    have hsecond : ∀ k < j.val, (second.set i bs[56 + i.val]!)[k]! = bs[56 + k]! := by
      intro k hk
      by_cases eq : i.val = k
      · rw [read_set _ _ _ _ eq (by change k < 56; omega), eq]
      · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
        exact h₂ k (by omega)
    obtain ⟨a, b, e, ha, hb⟩ := uniform_split_loop bs (first.set i bs[i.val]!)
      (second.set i bs[56 + i.val]!) j (by omega) hfirst hsecond
    refine ⟨a, b, loop_next ?_ e, ha, hb⟩
    have hv : offset.val = 56 + i.val := rfl
    simp only [decaf.DecafPoint.from_uniform_bytes_loop.body, show i < 56#usize from h, ite_true,
      index_ok bs i (by change i.val < 112; omega), bind_ok, update_ok first i _ h,
      eoffset, index_ok bs offset (by change offset.val < 112; omega), hv,
      update_ok second i _ h, ej]
  · exact ⟨first, second, loop_last (by
      simp only [decaf.DecafPoint.from_uniform_bytes_loop.body, show ¬ i < 56#usize from h, ite_false]),
      fun k hk => h₁ k (by omega), fun k hk => h₂ k (by omega)⟩
termination_by 56 - i.val

theorem rust_decaf_from_uniform_bytes_spec (bs : Array U8 112#usize) :
    ∃ P, decaf.DecafPoint.from_uniform_bytes bs = ok P ∧ ValidDecafRust P ∧
      toModelPoint P = Decaf.fromUniformBytes (Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩) := by
  obtain ⟨a, b, e, ha, hb⟩ := uniform_split_loop bs
    (Array.repeat 56#usize 0#u8) (Array.repeat 56#usize 0#u8) 0#usize (by decide)
    (by simp) (by simp)
  obtain ⟨A, eA, hA, lA⟩ := rust_decaf_map_spec a
  obtain ⟨B, eB, hB, lB⟩ := rust_decaf_map_spec b
  obtain ⟨P, eP, hP, lP⟩ := rust_decaf_add_trait_spec A B hA hB
  have output : decaf.DecafPoint.from_uniform_bytes bs = ok P := by
    rw [decaf.DecafPoint.from_uniform_bytes, e, bind_ok]
    change Std.bind (decaf.DecafPoint.map a) _ = _
    simp only [eA, eB, eP, bind_ok]
  refine ⟨P, output, hP, ?_⟩
  have la : toByteVector a = (Vector.ofFn fun i : Fin 56 => ⟨bs[i.val]!.bv⟩) := by
    apply Vector.ext
    intro i hi
    rw [vector_byte _ _ hi, Vector.getElem_ofFn, ha i hi]
  have lb : toByteVector b = (Vector.ofFn fun i : Fin 56 => ⟨bs[56+i.val]!.bv⟩) := by
    apply Vector.ext
    intro i hi
    rw [vector_byte _ _ hi, Vector.getElem_ofFn, hb i hi]
  rw [lP, lA, lB, la, lb, Decaf.fromUniformBytes]
  simp only [Vector.getElem_ofFn]

/-- RFC 9496 Appendix B.1 encodes the generator as 28 bytes of 0x66 followed by 28 bytes of 0x33. -/
def rfc9496GeneratorBytes : Array U8 56#usize :=
  Array.from (List.ofFn fun i : Fin 56 => if i.val < 28 then 0x66#u8 else 0x33#u8) (by simp)

private theorem generator_bytes_model :
    toByteVector rfc9496GeneratorBytes =
      Vector.ofFn (fun i : Fin 56 => if i.val < 28 then 0x66 else 0x33) := by
  decide +kernel

theorem rust_decaf_generator_spec :
    ValidDecafRust decaf.DecafPoint.GENERATOR ∧
      toModelPoint decaf.DecafPoint.GENERATOR = Decaf.generator ∧
      DecafEq (scalarAction q (toModelPoint decaf.DecafPoint.GENERATOR)) Edwards.identity ∧
      (∀ n, 0 < n → n < q →
        ¬ DecafEq (scalarAction n (toModelPoint decaf.DecafPoint.GENERATOR)) Edwards.identity) ∧
      decaf.DecafPoint.compress decaf.DecafPoint.GENERATOR = ok rfc9496GeneratorBytes := by
  refine ⟨generator_valid, generator_model, ?_, ?_, ?_⟩
  · rw [generator_model]
    exact (Decaf.generator_order_q q).mpr (Nat.dvd_refl q)
  · rw [generator_model]
    intro n hn hlt h
    exact (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hn ((Decaf.generator_order_q n).mp h))
  · obtain ⟨bs, e, lb, _⟩ := rust_decaf_compress_spec _ generator_valid
    rw [generator_model, Decaf.generator_encoding_rfc, ← generator_bytes_model] at lb
    exact (bytes56_injective lb) ▸ e


private theorem multiScalarPrefix_even (scalars : Slice scalar.Scalar)
    (points : Slice Point) (n : Nat) (hc : ∀ i < n, ValidDecafRust points.val[i]!) :
    IsEven (multiScalarPrefix scalars (fun i => points.val[i]!) n) := by
  induction n with
  | zero => exact even_identity
  | succ n ih =>
    have tail := hc n (Nat.lt_succ_self _)
    have pref (i : Nat) (hi : i < n) := hc i (Nat.lt_succ_of_lt hi)
    exact even_add (multiScalarPrefix_onCurve scalars _ n (fun i hi => (pref i hi).1))
      (scalarAction_onCurve _ tail.1.2) (ih pref) (even_scalarAction _ tail.1.2 tail.2)

theorem rust_decaf_vartime_multiscalar_mul_spec (scalars : Slice scalar.Scalar) (points : Slice Point)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, ValidDecafRust points.val[i]!) :
    (decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        ValidDecafRust R ∧ ProjEq (toModelPoint R) (multiScalarSum scalars points)) := by
  have spec := rust_vartime_multiscalar_mul_spec
    decaf.DecafPoint.Insts.Curve448EdwardsEdwardsRepresentative scalars points
    (fun i => points.val[i]!) hs (fun i hi => by
      change ok points.val[i] = ok points.val[i]!
      rw [getElem!_pos points.val i hi])
    (fun i hi => (hp i hi).1)
  by_cases same : scalars.val.length = points.val.length
  · obtain ⟨R,eR,hR,lR⟩ := spec.2 same
    have result : decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok (some R) := by
      simp only [decaf.DecafPoint.vartime_multiscalar_mul, eR, bind_ok, core.option.Option.map_some,
        P.Insts.CoreOpsFunctionFnOnceTupleEdwardsPointDecafPoint,
        P.Insts.CoreOpsFunctionFnOnceTupleEdwardsPointDecafPoint.call_once, decaf.DecafPoint.constructor]
      exact bind_ok _ _
    have hinputs : ∀ i < scalars.val.length, ValidDecafRust points.val[i]! :=
      fun i hi => hp i (same ▸ hi)
    have mCurve := multiScalarPrefix_onCurve scalars (fun i => points.val[i]!) _ (fun i hi => (hinputs i hi).1)
    have even := multiScalarPrefix_even scalars points scalars.val.length hinputs
    refine ⟨?_, fun _ => ⟨R,result,⟨hR,?_⟩,lR⟩⟩
    · rw [result]
      simp [same]
    · exact (even_congr hR.2 mCurve (decaf_of_proj hR.2 mCurve lR)).mpr even
  · have result : decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok none := by
      simp only [decaf.DecafPoint.vartime_multiscalar_mul, spec.1.mpr same, bind_ok, core.option.Option.map_none]
    exact ⟨⟨fun _ => same, fun _ => result⟩, fun h => (same h).elim⟩

end Curve448Core.DecafProofs
