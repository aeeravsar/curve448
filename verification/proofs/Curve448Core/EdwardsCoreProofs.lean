import Curve448Core.FieldCompleteProofs
import Curve448Core.FastEdwardsProofs
import Curve448Core.ScalarCompleteProofs
import Curve448Math.Edwards

/-! Refinements of the extracted Edwards448 point arithmetic and encodings. -/

open Aeneas Aeneas.Std Result ControlFlow
open scoped BigOperators
open Curve448Math (p q)
open curve448 curve448.field

namespace Curve448Core.EdwardsProofs

open Curve448Math

open FieldProofs FieldCompleteProofs
open ScalarCompleteProofs (rust_scalar_to_bytes_spec)
open Curve448Math.Edwards (OnCurve ProjEq scalarAction)
open Curve448Math.PrimeP (F d residue isNeg sqrtRatioM1)
local notation "Point" => edwards.EdwardsPoint

set_option Elab.async false
set_option maxRecDepth 3000
set_option exponentiation.threshold 1024
set_option maxHeartbeats 1000000

instance (x : FieldElement) : Decidable (ValidRust x) :=
  decidable_of_iff (∀ i : Fin 8, x[i.val]!.val < B)
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.isLt⟩

abbrev ValidPointRust (P : Point) : Prop :=
  FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y ∧ FieldProofs.ValidRust P.z

def toModelPoint (P : Point) : Curve448Math.Edwards.Coords :=
  ⟨toField P.x, toField P.y, toField P.z⟩

abbrev OnCurveRust (P : Point) : Prop := ValidPointRust P ∧ OnCurve (toModelPoint P)


open FastEdwardsProofs

abbrev rustClass (P : Point) (hp : OnCurveRust P) : EdwardsGroup :=
  pointClass (toModelPoint P) hp.2

theorem onCurveRust {P : Point} (hv : ValidPointRust P) (h : OnCurve (toModelPoint P)) : OnCurveRust P :=
  ⟨hv, h⟩

/-- The MIR projects the extended tuple onto its first three coordinates. -/
theorem rust_edwards_from_extended_spec (x y z t : FieldElement) :
    edwards.EdwardsPoint.from_extended x y z t = ok (⟨x, y, z⟩ : Point) ∧
      toModelPoint ⟨x, y, z⟩ = ⟨toField x, toField y, toField z⟩ ∧
      (FieldProofs.ValidRust x → FieldProofs.ValidRust y → FieldProofs.ValidRust z →
        ValidPointRust ⟨x, y, z⟩) := ⟨rfl, rfl, fun hx hy hz => ⟨hx, hy, hz⟩⟩

theorem rust_edwards_to_extended_spec (P : Point) (hp : ValidPointRust P) :
    ∃ x y z t, edwards.EdwardsPoint.to_extended P = ok (x, y, z, t) ∧
      FieldProofs.ValidRust x ∧ FieldProofs.ValidRust y ∧
      FieldProofs.ValidRust z ∧ FieldProofs.ValidRust t ∧
      (toField x, toField y, toField z, toField t) = (toField P.x * toField P.z,
        toField P.y * toField P.z, (toField P.z)^2, toField P.x * toField P.y) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec P.x P.z hp.1 hp.2.2
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec P.y P.z hp.2.1 hp.2.2
  obtain ⟨z, ez, hz, lz⟩ := rust_square_spec P.z hp.2.2
  obtain ⟨t, et, ht, lt⟩ := rust_mul_spec P.x P.y hp.1 hp.2.1
  exact ⟨x, y, z, t, by
    simp only [edwards.EdwardsPoint.to_extended, rust_mul_trait, ex, ey, ez, et, bind_ok],
    hx, hy, hz, ht, by simp only [lx, ly, lz, lt]⟩

theorem rust_edwards_identity_spec :
    ∃ R, edwards.EdwardsPoint.IDENTITY = ok R ∧ OnCurveRust R ∧ toModelPoint R = Curve448Math.Edwards.identity := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  have h : toModelPoint ⟨FieldElement.ZERO, o, o⟩ = Curve448Math.Edwards.identity := by
    simp only [toModelPoint, rust_zero_field, lo, Curve448Math.Edwards.identity]
  exact ⟨_, by simp only [edwards.EdwardsPoint.IDENTITY, eo, bind_ok, edwards.EdwardsPoint.from_extended],
    onCurveRust ⟨rust_zero_valid, ho, ho⟩ (h ▸ Curve448Math.Edwards.identity_onCurve), h⟩

theorem rust_edwards_basepoint_spec :
    ∃ R, edwards.EdwardsPoint.BASEPOINT = ok R ∧ OnCurveRust R ∧ toModelPoint R = Curve448Math.Edwards.basepoint := by
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  have call := edwards.EdwardsPoint.BASEPOINT.eq_def
  rw [eo, bind_ok] at call
  refine ⟨_, call, ?_, ?_⟩
  · refine onCurveRust ⟨by dsimp only; decide, by dsimp only; decide, ho⟩ ?_
    rw [show toModelPoint _ = Curve448Math.Edwards.basepoint by
      simp only [toModelPoint, lo, Curve448Math.Edwards.basepoint, Edwards.Coords.mk.injEq]
      decide]
    exact Curve448Math.Edwards.basepoint_onCurve
  · simp only [toModelPoint, lo, Curve448Math.Edwards.basepoint, Edwards.Coords.mk.injEq]
    decide

theorem rust_edwards_add_spec (P Q : Point) (hp : ValidPointRust P) (hq : ValidPointRust Q) :
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Curve448Math.Edwards.add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec P.z Q.z hp.2.2 hq.2.2
  obtain ⟨b, eb, hb, lb⟩ := rust_square_spec a ha
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec P.x Q.x hp.1 hq.1
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_spec P.y Q.y hp.2.1 hq.2.1
  obtain ⟨cd, ecd, hcd, lcd⟩ := rust_mul_spec c d hc hd
  obtain ⟨cdk, ecdk, hcdk, lcdk⟩ := rust_mul_small_spec cd hcd 39081#u32
  obtain ⟨e, ee, he, le⟩ := rust_neg_spec cdk hcdk
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec b e hb he
  obtain ⟨g, eg, hg, lg⟩ := rust_add_spec b e hb he
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨t, et, ht, lt⟩ := rust_add_spec Q.x Q.y hq.1 hq.2.1
  obtain ⟨h, eh, hh, lh⟩ := rust_mul_spec s t hs ht
  obtain ⟨af, eaf, haf, laf⟩ := rust_mul_spec a f ha hf
  obtain ⟨h_c, eh_c, hh_c, lh_c⟩ := rust_sub_spec h c hh hc
  obtain ⟨h_cd, eh_cd, hh_cd, lh_cd⟩ := rust_sub_spec h_c d hh_c hd
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec af h_cd haf hh_cd
  obtain ⟨ag, eag, hag, lag⟩ := rust_mul_spec a g ha hg
  obtain ⟨dc, edc, hdc, ldc⟩ := rust_sub_spec d c hd hc
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec ag dc hag hdc
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec f g hf hg
  exact ⟨⟨x, y, z⟩, by
    simp only [edwards.EdwardsPoint.add, rust_mul_trait, rust_add_trait, rust_sub_trait, rust_neg_trait,
      ea, eb, ec, ed, ecd, ecdk, ee, ef, eg, es, et, eh, eaf, eh_c, eh_cd, ex,
      eag, edc, ey, ez, bind_ok], ⟨hx, hy, hz⟩, by
    simp only [Curve448Math.Edwards.add, toModelPoint, lx, ly, lz, laf, lh_cd, lag, ldc, lh_c, lh, ls, lt,
      lf, lg, lb, le, lcdk, lcd, lc, ld, la]
    simp only [Edwards.Coords.mk.injEq, show residue (39081#u32).val = (39081 : F) from rfl]
    clear * - P Q
    exact ⟨by grobner, by grobner, by grobner⟩⟩

abbrev Affine := edwards.AffinePoint

instance : Inhabited Affine :=
  ⟨⟨FieldElement.ZERO, FieldElement.ZERO⟩⟩

theorem one_array :
    FieldElement.ONE = ok (Array.make 8#usize
      [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]) := by
  have shift : 1#u64 >>> 56#i32 = ok 0#u64 :=
    (shr_ok 1#u64 (by decide)).trans (congrArg ok (UScalar.eq_of_val_eq (by decide)))
  simp only [FieldElement.ONE.eq_def, FieldElement.from_u64, mask_ok, bind_ok, lift, shift]
  rfl

/-- Embed an affine table entry with projective denominator one. -/
def affineModel (Q : edwards.AffinePoint) : Edwards.Coords :=
  ⟨toField Q.x, toField Q.y, 1⟩

theorem rust_edwards_add_affine_spec (P : Point) (Q : edwards.AffinePoint)
    (hp : ValidPointRust P) (hq : FieldProofs.ValidRust Q.x ∧ FieldProofs.ValidRust Q.y) :
    ∃ R, edwards.EdwardsPoint.add_affine P Q = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Edwards.add (toModelPoint P) (affineModel Q) := by
  obtain ⟨b, eb, hb, lb⟩ := rust_square_spec P.z hp.2.2
  obtain ⟨c, ec, hc, lc⟩ := rust_mul_spec P.x Q.x hp.1 hq.1
  obtain ⟨d, ed, hd, ld⟩ := rust_mul_spec P.y Q.y hp.2.1 hq.2
  obtain ⟨cd, ecd, hcd, lcd⟩ := rust_mul_spec c d hc hd
  obtain ⟨cdk, ecdk, hcdk, lcdk⟩ := rust_mul_small_spec cd hcd 39081#u32
  obtain ⟨e, ee, he, le⟩ := rust_neg_spec cdk hcdk
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec b e hb he
  obtain ⟨g, eg, hg, lg⟩ := rust_add_spec b e hb he
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨t, et, ht, lt⟩ := rust_add_spec Q.x Q.y hq.1 hq.2
  obtain ⟨h, eh, hh, lh⟩ := rust_mul_spec s t hs ht
  obtain ⟨af, eaf, haf, laf⟩ := rust_mul_spec P.z f hp.2.2 hf
  obtain ⟨h_c, eh_c, hh_c, lh_c⟩ := rust_sub_spec h c hh hc
  obtain ⟨h_cd, eh_cd, hh_cd, lh_cd⟩ := rust_sub_spec h_c d hh_c hd
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec af h_cd haf hh_cd
  obtain ⟨ag, eag, hag, lag⟩ := rust_mul_spec P.z g hp.2.2 hg
  obtain ⟨dc, edc, hdc, ldc⟩ := rust_sub_spec d c hd hc
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec ag dc hag hdc
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec f g hf hg
  exact ⟨⟨x, y, z⟩, by
    simp only [edwards.EdwardsPoint.add_affine, rust_mul_trait, rust_add_trait, rust_sub_trait, rust_neg_trait,
      eb, ec, ed, ecd, ecdk, ee, ef, eg, es, et, eh, eaf, eh_c, eh_cd, ex,
      eag, edc, ey, ez, bind_ok], ⟨hx, hy, hz⟩, by
    simp only [Edwards.add, toModelPoint, affineModel, Lean.Grind.Semiring.mul_one, lx, ly, lz, laf, lh_cd, lag, ldc, lh_c, lh, ls, lt,
      lf, lg, lb, le, lcdk, lcd, lc, ld]
    simp only [Edwards.Coords.mk.injEq, show residue (39081#u32).val = (39081 : F) from rfl]
    clear * - P Q
    exact ⟨by grobner, by grobner, by grobner⟩⟩

theorem rust_edwards_sub_affine_spec (P : Point) (Q : edwards.AffinePoint)
    (hp : ValidPointRust P) (hq : FieldProofs.ValidRust Q.x ∧ FieldProofs.ValidRust Q.y) :
    ∃ R, edwards.EdwardsPoint.sub_affine P Q = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Edwards.add (toModelPoint P) (Edwards.neg (affineModel Q)) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_neg_spec Q.x hq.1
  obtain ⟨R, eR, hR, lR⟩ :=
    rust_edwards_add_affine_spec P { Q with x := x } hp ⟨hx, hq.2⟩
  refine ⟨R, by simp only [edwards.EdwardsPoint.sub_affine, rust_neg_trait, ex, bind_ok, eR],
    hR, ?_⟩
  rw [lR]
  simp only [affineModel, Edwards.neg, lx]

theorem rust_edwards_double_spec (P : Point) (hp : ValidPointRust P) :
    ∃ R, edwards.EdwardsPoint.double P = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Curve448Math.Edwards.double (toModelPoint P) := by
  obtain ⟨s, es, hs, ls⟩ := rust_add_spec P.x P.y hp.1 hp.2.1
  obtain ⟨b, eb, hb, lb⟩ := rust_square_spec s hs
  obtain ⟨c, ec, hc, lc⟩ := rust_square_spec P.x hp.1
  obtain ⟨d, ed, hd, ld⟩ := rust_square_spec P.y hp.2.1
  obtain ⟨e, ee, he, le⟩ := rust_add_spec c d hc hd
  obtain ⟨h, eh, hh, lh⟩ := rust_square_spec P.z hp.2.2
  obtain ⟨hh', eh', hhh, lh'⟩ := rust_mul_small_spec h hh 2#u32
  obtain ⟨j, ej, hj, lj⟩ := rust_sub_spec e hh' he hhh
  obtain ⟨f, ef, hf, lf⟩ := rust_sub_spec b e hb he
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec f j hf hj
  obtain ⟨g, eg, hg, lg⟩ := rust_sub_spec c d hc hd
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec e g he hg
  obtain ⟨z, ez, hz, lz⟩ := rust_mul_spec e j he hj
  exact ⟨⟨x, y, z⟩, by
    simp only [edwards.EdwardsPoint.double, rust_add_trait, rust_sub_trait, rust_mul_trait, es, eb, ec,
      ed, ee, eh, eh', ej, ef, ex, eg, ey, ez, bind_ok], ⟨hx, hy, hz⟩, by
    simp only [Curve448Math.Edwards.double, toModelPoint, lx, ly, lz, lf, lg, lj, lb, ls, le, lc, ld, lh', lh]
    rfl⟩

theorem rust_edwards_add_onCurve (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧ OnCurveRust R ∧
      toModelPoint R = Curve448Math.Edwards.add (toModelPoint P) (toModelPoint Q) := by
  obtain ⟨R, e, hv, h⟩ := rust_edwards_add_spec P Q hp.1 hq.1
  exact ⟨R, e, onCurveRust hv (h ▸ Curve448Math.Edwards.add_complete hp.2 hq.2), h⟩

theorem rust_edwards_double_onCurve (P : Point) (hp : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.double P = ok R ∧ OnCurveRust R ∧
      toModelPoint R = Curve448Math.Edwards.double (toModelPoint P) := by
  obtain ⟨R, e, hv, h⟩ := rust_edwards_double_spec P hp.1
  exact ⟨R, e, onCurveRust hv (h ▸ Curve448Math.Edwards.double_complete hp.2), h⟩

theorem rust_edwards_neg_ref_spec (P : Point) (hp : ValidPointRust P) :
    ∃ R, Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      ValidPointRust R ∧ toModelPoint R = Curve448Math.Edwards.neg (toModelPoint P) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_neg_spec P.x hp.1
  exact ⟨⟨x, P.y, P.z⟩, by
    simp only [Shared0EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg, rust_neg_trait, ex, bind_ok],
    ⟨hx, hp.2⟩, by simp only [toModelPoint, Curve448Math.Edwards.neg, lx]⟩

theorem rust_edwards_neg_spec (P : Point) (hp : ValidPointRust P) :
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧
      ValidPointRust R ∧ toModelPoint R = Curve448Math.Edwards.neg (toModelPoint P) :=
  rust_edwards_neg_ref_spec P hp

theorem rust_edwards_sub_spec (P Q : Point) (hp : ValidPointRust P) (hq : ValidPointRust Q) :
    ∃ R, edwards.EdwardsPoint.sub P Q = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Curve448Math.Edwards.add (toModelPoint P) (Curve448Math.Edwards.neg (toModelPoint Q)) := by
  obtain ⟨N, en, hn, ln⟩ := rust_edwards_neg_ref_spec Q hq
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_add_spec P N hp hn
  exact ⟨R, by simp only [edwards.EdwardsPoint.sub, en, bind_ok, er], hr, by rw [lr, ln]⟩

theorem rust_edwards_mul_by_cofactor_spec (P : Point) (hp : ValidPointRust P) :
    ∃ R, edwards.EdwardsPoint.mul_by_cofactor P = ok R ∧ ValidPointRust R ∧
      toModelPoint R = Curve448Math.Edwards.double (Curve448Math.Edwards.double (toModelPoint P)) := by
  obtain ⟨D, ed, hd, ld⟩ := rust_edwards_double_spec P hp
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_double_spec D hd
  exact ⟨R, by simp only [edwards.EdwardsPoint.mul_by_cofactor, ed, bind_ok, er], hr, by rw [lr, ld]⟩

theorem rust_edwards_conditional_select_spec (P Q : Point) (choice : U8)
    (hp : ValidPointRust P) (hq : ValidPointRust Q) :
    ∃ R, edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select P Q choice = ok R ∧
      ValidPointRust R ∧ (choice = 0#u8 → R = P) ∧ (choice = 1#u8 → R = Q) := by
  obtain ⟨x, ex, hx, x0, x1⟩ := rust_conditional_select_spec P.x Q.x choice hp.1 hq.1
  obtain ⟨y, ey, hy, y0, y1⟩ := rust_conditional_select_spec P.y Q.y choice hp.2.1 hq.2.1
  obtain ⟨z, ez, hz, z0, z1⟩ := rust_conditional_select_spec P.z Q.z choice hp.2.2 hq.2.2
  exact ⟨⟨x, y, z⟩, by
    simp only [edwards.EdwardsPoint.Insts.SubtleConditionallySelectable.conditional_select, ex, ey, ez, bind_ok],
    ⟨hx, hy, hz⟩, fun h => by rw [x0 h, y0 h, z0 h],
    fun h => by rw [x1 h, y1 h, z1 h]⟩

theorem rust_edwards_conditional_assign_spec (P Q : Point) (choice : U8)
    (hp : ValidPointRust P) (hq : ValidPointRust Q) :
    ∃ R, subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable P Q choice = ok R ∧
      ValidPointRust R ∧ (choice = 0#u8 → R = P) ∧ (choice = 1#u8 → R = Q) :=
  rust_edwards_conditional_select_spec P Q choice hp hq

@[simp] theorem rust_edwards_sub_ref_trait (P Q : Point) :
    Shared1EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub P Q =
      edwards.EdwardsPoint.sub P Q := rfl

@[simp] theorem rust_edwards_sub_trait (P Q : Point) :
    edwards.EdwardsPoint.Insts.CoreOpsArithSubEdwardsPointEdwardsPoint.sub P Q = edwards.EdwardsPoint.sub P Q := rfl

@[simp] theorem rust_edwards_clone_spec (P : Point) :
    edwards.EdwardsPoint.Insts.CoreCloneClone.clone P = ok P := rfl

theorem rust_edwards_zeroize_spec (P : Point) :
    edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize P = edwards.EdwardsPoint.IDENTITY := by
  unfold edwards.EdwardsPoint.Insts.ZeroizeZeroize.zeroize FieldElement.Insts.ZeroizeZeroize.zeroize
  obtain ⟨x, ex⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) P.x
  obtain ⟨y, ey⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) P.y
  obtain ⟨z, ez⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) P.z
  simp only [ex, ey, ez, bind_ok]

def choiceByte (b : Bool) : U8 := if b then 1#u8 else 0#u8

private theorem choice_and_prop (a b : Prop) [Decidable a] [Decidable b] :
    ((if a then 1#u8 else 0#u8) &&& (if b then 1#u8 else 0#u8)) =
      (if a ∧ b then 1#u8 else 0#u8) := by
  by_cases ha : a <;> by_cases hb : b
  · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩]
    rfl
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]

theorem byte_ct_eq (a b : U8) :
    _root_.U8.Insts.SubtleConstantTimeEq.ct_eq a b = ok (if a = b then 1#u8 else 0#u8) := by
  simp only [_root_.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]

instance projEqDecidable (P Q : Curve448Math.Edwards.Coords) :
    Decidable (ProjEq P Q) := by unfold ProjEq; infer_instance

theorem rust_edwards_ct_eq_spec (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    edwards.EdwardsPoint.Insts.SubtleConstantTimeEq.ct_eq P Q =
      ok (if ProjEq (toModelPoint P) (toModelPoint Q) then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, nx⟩ := rust_mul_spec P.x Q.z hp.1.1 hq.1.2.2
  obtain ⟨x', ex', hx', nx'⟩ := rust_mul_spec Q.x P.z hq.1.1 hp.1.2.2
  obtain ⟨y, ey, hy, ny⟩ := rust_mul_spec P.y Q.z hp.1.2.1 hq.1.2.2
  obtain ⟨y', ey', hy', ny'⟩ := rust_mul_spec Q.y P.z hq.1.2.1 hp.1.2.2
  simp only [edwards.EdwardsPoint.Insts.SubtleConstantTimeEq.ct_eq, rust_mul_trait, ex, ex', ey, ey',
    bind_ok, rust_ct_eq_spec x x' hx hx', rust_ct_eq_spec y y' hy hy', nx, nx', ny, ny',
    subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand]
  exact congrArg ok (choice_and_prop _ _)

theorem rust_edwards_eq_spec (P Q : Point) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    edwards.EdwardsPoint.Insts.CoreCmpPartialEqEdwardsPoint.eq P Q =
      ok (decide (ProjEq (toModelPoint P) (toModelPoint Q))) := by
  rw [edwards.EdwardsPoint.Insts.CoreCmpPartialEqEdwardsPoint.eq, rust_edwards_ct_eq_spec P Q hp hq, bind_ok]
  unfold Bool.Insts.CoreConvertFromChoice.from
  split <;> simp_all

theorem rust_compressed_edwards_ct_eq_spec (a b : Array U8 57#usize) :
    edwards.CompressedEdwardsY.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp only [edwards.CompressedEdwardsY.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok]
  exact array_ct_eq_spec _ byte_ct_eq a b

/-! ### Compression and the shared byte prefix -/

def toModelBytes (bs : Array U8 57#usize) : Vector UInt8 57 :=
  Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩

theorem modelBytes_at (bs : Array U8 57#usize) (i : Nat) (hi : i < 57) :
    (toModelBytes bs)[i].toNat = bs[i]!.val := by
  simp only [toModelBytes, Vector.getElem_ofFn]
  rfl

private theorem modelBytes_injective : Function.Injective toModelBytes := by
  intro a b h
  apply array_ext_of_reads
  intro i hi
  apply UScalar.eq_of_val_eq
  rw [← modelBytes_at a i hi, ← modelBytes_at b i hi, h]

theorem next_byte_index (i : Usize) (hi : i.val < 57) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  have h : i.val + (1#usize).val ≤ UScalar.cMax .Usize := by
    change i.val + 1 ≤ UScalar.cMax .Usize
    exact Nat.le_trans (by omega : i.val + 1 ≤ 57) (by decide)
  exact ⟨_, next_index i 1#usize h, rfl⟩

private theorem copy_payload {n : Usize} {S T : Type} (hn : 56 ≤ n.val)
    (body : S → Result (ControlFlow S T)) (state : Array U8 n → Usize → S)
    (finish : Array U8 n → T) (byte : Nat → U8)
    (step : ∀ out i, i.val < 56 → ∃ j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state (out.set i (byte i.val)) j)))
    (stop : ∀ out i, ¬ i.val < 56 → body (state out i) = ok (done (finish out)))
    (out : Array U8 n) (i : Usize) (hi : i.val ≤ 56)
    (pre : ∀ k < i.val, out[k]! = byte k) :
    ∃ r, loop body (state out i) = ok (finish r) ∧ ∀ k < 56, r[k]! = byte k := by
  by_cases h : i.val < 56
  · obtain ⟨j, hj, ej⟩ := step out i h
    obtain ⟨r, er, hr⟩ := copy_payload hn body state finish byte step stop
      (out.set i (byte i.val)) j (by omega) (by
        intro k hk
        by_cases eq : i.val = k
        · rw [read_set _ _ _ _ eq (by omega), eq]
        · rw [Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact pre k (by omega))
    exact ⟨r, loop_next ej er, hr⟩
  · exact ⟨out, loop_last (stop out i h), fun k hk => pre k (by omega)⟩
termination_by 56 - i.val

private theorem compress_payload_loop (ys : Array U8 56#usize) :
    ∃ r, edwards.EdwardsPoint.compress_loop (Array.repeat 57#usize 0#u8) ys 0#usize = ok r ∧
      ∀ k < 56, r[k]! = ys[k]! := by
  unfold edwards.EdwardsPoint.compress_loop
  apply copy_payload (by decide) _ (fun out i => (out, i)) id (fun k => ys[k]!)
  · intro out i hi
    obtain ⟨j, ej, hj⟩ := next_byte_index i (by omega)
    exact ⟨j, hj, by simp only [edwards.EdwardsPoint.compress_loop.body,
      show i < 56#usize from hi, ite_true, index_ok ys i hi, bind_ok,
      update_ok out i _ (by change i.val < 57; omega), ej]⟩
  · intro out i hi
    simp only [edwards.EdwardsPoint.compress_loop.body, show ¬ i < 56#usize from hi, ite_false, id_eq]
  · decide
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim

private theorem decompress_payload_loop (bs : Array U8 57#usize) :
    ∃ r, edwards.CompressedEdwardsY.decompress_loop bs (Array.repeat 56#usize 0#u8) 0#usize =
      ok (bs, r) ∧ ∀ k < 56, r[k]! = bs[k]! := by
  unfold edwards.CompressedEdwardsY.decompress_loop
  apply copy_payload (by decide) _ (fun out i => (bs, out, i)) (fun out => (bs, out))
    (fun k => bs[k]!)
  · intro out i hi
    obtain ⟨j, ej, hj⟩ := next_byte_index i (by omega)
    exact ⟨j, hj, by simp only [edwards.CompressedEdwardsY.decompress_loop.body,
      show i < 56#usize from hi, ite_true, index_ok bs i (by change i.val < 57; omega), bind_ok,
      update_ok out i _ hi, ej]⟩
  · intro out i hi
    simp only [edwards.CompressedEdwardsY.decompress_loop.body,
      show ¬ i < 56#usize from hi, ite_false]
  · decide
  · intro k hk
    exact (Nat.not_lt_zero k hk).elim

private theorem encode_sign (neg : Bool) :
    (choiceByte neg) <<< 7#i32 = ok (if neg then 128#u8 else 0#u8) := by
  cases neg <;> rfl

private theorem sign_byte_value (neg : Bool) :
    (if neg then 128#u8 else 0#u8).val = (if neg then (128 : UInt8) else 0).toNat := by
  cases neg <;> rfl

theorem rust_edwards_compress_spec (P : Point) (hp : OnCurveRust P) :
    ∃ bs : Array U8 57#usize, edwards.EdwardsPoint.compress P = ok bs ∧
      toModelBytes bs = Edwards.compress (toModelPoint P) := by
  obtain ⟨iz, eiz, hiz, liz, _, _⟩ := rust_invert_spec P.z hp.1.2.2
  obtain ⟨x, ex, hx, lx⟩ := rust_mul_spec P.x iz hp.1.1 hiz
  obtain ⟨y, ey, hy, ly⟩ := rust_mul_spec P.y iz hp.1.2.1 hiz
  obtain ⟨ys, eys, lys⟩ := rust_to_bytes_spec y hy
  obtain ⟨out, eout, hout⟩ := compress_payload_loop ys
  let sign : U8 := if isNeg (toField x) then 128#u8 else 0#u8
  let bs := out.set 56#usize sign
  have call : edwards.EdwardsPoint.compress P = ok bs := by
    simp only [edwards.EdwardsPoint.compress, rust_mul_trait, eiz, ex, ey, eys, eout, bind_ok]
    have eSign : FieldElement.is_negative x = ok (choiceByte (isNeg (toField x))) := by
      simpa only [isNeg, choiceByte, beq_iff_eq] using rust_is_negative_spec x hx
    have es : (choiceByte (isNeg (toField x))) <<< 7#i32 = ok sign := encode_sign _
    have eu : Array.update out 56#usize sign = ok bs := update_ok out 56#usize sign (by decide)
    simp only [eSign, bind_ok, subtle.Choice.unwrap_u8, es, eu]
  have bytes : toByteVector ys = toLEBytes 56 (toField y).val := by
    rw [← lys, ← leBytes_toByteVector, toLEBytes_leBytes]
  let tag : UInt8 := if isNeg (toField x) then 128 else 0
  have output : toModelBytes bs = (toByteVector ys).push tag := by
    apply Vector.ext
    intro i hi
    apply UInt8.toNat_inj.mp
    rw [modelBytes_at _ _ hi]
    by_cases h : i < 56
    · rw [Vector.getElem_push_lt h, vector_byte _ _ h]
      rw [show bs[i]! = out[i]! from Array.getElem!_Nat_set_ne _ _ _ _ (by change 56 ≠ i; omega), hout i h]
      rfl
    · obtain rfl : i = 56 := by omega
      rw [Vector.getElem_push_last, read_set out 56#usize sign 56 rfl hi]
      exact sign_byte_value _
  refine ⟨bs, call, ?_⟩
  rw [output, bytes]
  unfold tag
  rw [lx, ly, liz]
  rfl

/-! ### Fixed-window scalar multiplication -/

def doubleN (doublePoint : α → α) : Nat → α → α
  | 0, A => A
  | n + 1, A => doublePoint (doubleN doublePoint n A)

private def highNibble (b : UInt8) : Nat := (b >>> 4).toNat
private def lowNibble (b : UInt8) : Nat := (b &&& 0x0f).toNat

private theorem highNibble_eq (b : UInt8) : highNibble b = b.toNat / 16 := by
  rw [highNibble, UInt8.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  rfl

private theorem lowNibble_eq (b : UInt8) : lowNibble b = b.toNat % 16 := by
  rw [lowNibble, UInt8.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod b.toNat 4

private theorem highNibble_lt (b : UInt8) : highNibble b < 16 := by
  have hb : b.toNat < 256 := b.toNat_lt
  rw [highNibble_eq]
  omega

private theorem lowNibble_lt (b : UInt8) : lowNibble b < 16 := by
  rw [lowNibble_eq]
  exact Nat.mod_lt _ (by decide)

instance : Inhabited Point := ⟨⟨FieldElement.ZERO, FieldElement.ZERO, FieldElement.ZERO⟩⟩

private def TableMatches (P : Point) (table : Array Point 16#usize) (n : Nat) : Prop :=
  ∀ k < n, ValidPointRust table[k]! ∧ toModelPoint table[k]! = scalarAction k (toModelPoint P)

private theorem build_table_mir (P : Point) (hp : ValidPointRust P)
    (table : Array Point 16#usize) (i : Usize) (hi : 1 ≤ i.val) (hn : i.val ≤ 16)
    (pre : TableMatches P table i.val) :
    ∃ t, edwards.EdwardsPoint.mul_scalar_loop0 P table i = ok t ∧ TableMatches P t 16 := by
  by_cases h : i.val < 16
  · have hd : (1#usize).val ≤ i.val := hi
    let prev : Usize := UScalar.ofNatCore (i.val - (1#usize).val)
      (lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have ep : i - 1#usize = ok prev := sub_ok i 1#usize hd
    have vp : prev.val = i.val - 1 := UScalar.ofNatCore_val_eq _
    obtain ⟨A, ea, ha, la⟩ := rust_edwards_add_spec table[prev.val]! P (pre _ (by omega)).1 hp
    have la' : toModelPoint A = scalarAction i.val (toModelPoint P) := by
      rw [la, (pre _ (by omega : prev.val < i.val)).2,
        show i.val = prev.val + 1 by omega, scalarAction]
    obtain ⟨j, ej, hj⟩ := next_byte_index i (by omega)
    let t := table.set i A
    have step : edwards.EdwardsPoint.mul_scalar_loop0.body P table i = ok (cont (t, j)) := by
      simp only [edwards.EdwardsPoint.mul_scalar_loop0.body, show i < 16#usize from h, ite_true,
        ep, bind_ok, index_ok table prev (by change prev.val < 16; omega), ea, update_ok table i A h, ej, t]
    obtain ⟨r, er, hr⟩ := build_table_mir P hp t j (by omega) (by omega) (by
      intro k hk
      by_cases e : i.val = k
      · rw [show t[k]! = A from read_set _ _ _ _ e (by change k < 16; omega), ← e]
        exact ⟨ha, la'⟩
      · rw [show t[k]! = table[k]! from Array.getElem!_Nat_set_ne _ _ _ _ e]
        exact pre k (by omega))
    exact ⟨r, loop_next step er, hr⟩
  · exact ⟨table, loop_last (by simp only [edwards.EdwardsPoint.mul_scalar_loop0.body,
      show ¬ i < 16#usize from h, ite_false]), fun k hk => pre k (by omega)⟩
termination_by 16 - i.val

private theorem assign_digit (A B : Point) (ha : ValidPointRust A) (hb : ValidPointRust B)
    (digit index : U8) :
    subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable A B
        (if digit = index then 1#u8 else 0#u8) =
      ok (if digit = index then B else A) := by
  by_cases h : digit = index
  · obtain ⟨R, er, _, _, e⟩ := rust_edwards_conditional_assign_spec A B 1#u8 ha hb
    simp only [h, ite_true]
    exact er.trans (congrArg ok (e rfl))
  · obtain ⟨R, er, _, e, _⟩ := rust_edwards_conditional_assign_spec A B 0#u8 ha hb
    simp only [h, ite_false]
    exact er.trans (congrArg ok (e rfl))

private abbrev TableIter := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Point)

private def tableIter (table : Array Point 16#usize) (i : Usize) : TableIter :=
  ⟨⟨table.to_slice, i.val⟩, i⟩

private theorem scan_table_mir (P I : Point) (table : Array Point 16#usize)
    (ht : TableMatches P table 16) (digit : U8) (i : Usize) (hi16 : i.val ≤ 16)
    (A : Point) (ha : ValidPointRust A)
    (he : toModelPoint A =
      if digit.val < i.val then scalarAction digit.val (toModelPoint P) else toModelPoint I) :
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop1 (tableIter table i) digit A = ok R ∧
      ValidPointRust R ∧
      toModelPoint R =
        if digit.val < 16 then scalarAction digit.val (toModelPoint P) else toModelPoint I := by
  by_cases h : i.val < 16
  · obtain ⟨j, ej, hj⟩ := next_byte_index i (by omega)
    have hlen : i.val < (table.to_slice).len := by simpa [Slice.len, Array.val_to_slice] using h
    have hval : i.val < (table.to_slice).val.length := by simpa using h
    have item : (table.to_slice)[i.val] = table[i.val]! := by
      refine (Slice.getElem_Nat_eq _ _ hval).trans ?_
      simp only [Array.val_to_slice, Array.getElem!_Nat_eq, getElem!_pos table.val i.val (by simpa using h)]
    let index : U8 := UScalar.cast .U8 i
    have hi : index.val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq _ _
      (by change i.val < 256; omega)
    have eq : digit = index ↔ digit.val = i.val := by
      rw [← hi]
      exact ⟨congrArg UScalar.val, UScalar.eq_of_val_eq⟩
    let B := table[i.val]!
    let A' := if digit = index then B else A
    have en : core.slice.iter.IteratorSliceIter.next (tableIter table i).iter =
        ok (some B, (tableIter table j).iter) := by
      unfold core.slice.iter.IteratorSliceIter.next
      rw [dite_eq_left (show (tableIter table i).iter.i < (tableIter table i).iter.slice.len from hlen)]
      change ok (some (table.to_slice)[i.val], core.slice.iter.Iter.mk table.to_slice (i.val + 1)) =
        ok (some B, core.slice.iter.Iter.mk table.to_slice j.val)
      rw [item, hj]
    have een : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Point) (tableIter table i) =
        ok (some (i, B), tableIter table j) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      change Std.bind (core.slice.iter.IteratorSliceIter.next (tableIter table i).iter) _ = _
      rw [en, bind_ok]
      change Std.bind (i + 1#usize) _ = _
      rw [ej, bind_ok]
      rfl
    have step : edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop1.body digit
        (tableIter table i) A = ok (cont (tableIter table j, A')) := by
      simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop1.body, een, bind_ok, lift, byte_ct_eq]
      have ea := assign_digit A B ha (ht _ h).1 digit index
      change Std.bind (subtle.ConditionallySelectable.conditional_assign.default
        edwards.EdwardsPoint.Insts.SubtleConditionallySelectable A B
        (if digit = index then 1#u8 else 0#u8)) _ = _
      rw [ea, bind_ok]
    have ha' : ValidPointRust A' := by
      by_cases hdi : digit = index
      · rw [show A' = B from ite_eq_left hdi]
        exact (ht _ h).1
      · rwa [show A' = A from ite_eq_right hdi]
    have he' : toModelPoint A' =
        if digit.val < j.val then scalarAction digit.val (toModelPoint P) else toModelPoint I := by
      by_cases hdi : digit = index
      · have e := eq.mp hdi
        rw [show A' = B from ite_eq_left hdi, (ht _ h).2, e, ite_eq_left (by omega)]
      · have ne : digit.val ≠ i.val := fun e => hdi (eq.mpr e)
        rw [show A' = A from ite_eq_right hdi, he]
        by_cases hlt : digit.val < i.val
        · rw [ite_eq_left hlt, ite_eq_left (by omega : digit.val < j.val)]
        · rw [ite_eq_right hlt, ite_eq_right (by omega : ¬ digit.val < j.val)]
    obtain ⟨R, er, hr, lr⟩ := scan_table_mir P I table ht digit j (by omega) A' ha' he'
    exact ⟨R, loop_next step er, hr, lr⟩
  · have hlen : ¬ (tableIter table i).iter.i < (tableIter table i).iter.slice.len := by
      simpa [tableIter, Slice.len, Array.val_to_slice] using h
    have en : core.slice.iter.IteratorSliceIter.next (tableIter table i).iter =
        ok (none, (tableIter table i).iter) := by
      rw [core.slice.iter.IteratorSliceIter.next, dite_eq_right hlen]
    have een : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter Point) (tableIter table i) =
        ok (none, tableIter table i) := by
      unfold core.iter.adapters.enumerate.IteratorEnumerate.next
      change Std.bind (core.slice.iter.IteratorSliceIter.next (tableIter table i).iter) _ = _
      rw [en, bind_ok]
      rfl
    refine ⟨A, loop_last ?_, ha, ?_⟩
    · simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop1.body, een, bind_ok]
      rfl
    · rw [he, show i.val = 16 by omega]
termination_by 16 - i.val

private theorem double_step (A B : Point) (i j : I32) (hi : i < 4#i32)
    (hj : i + 1#i32 = ok j) (h : edwards.EdwardsPoint.double A = ok B) :
    edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop0.body A i = ok (cont (B, j)) := by
  simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop0.body, hi, ite_true, h, hj, bind_ok]

private theorem signed_add_one (x y : I32)
    (hb : IScalar.inBounds .I32 (x.val + (1#i32).val))
    (he : x.val + (1#i32).val = y.val) : x + 1#i32 = ok y := by
  have hc := (IScalar.check_bounds_eq_inBounds _ _).mpr hb
  change IScalar.tryMk .I32 (x.val + (1#i32).val) = _
  simp only [IScalar.tryMk, IScalar.tryMkOpt, dite_eq_left hc, Result.ofOption]
  exact congrArg ok (IScalar.eq_of_val_eq ((IScalar.ofInt_val_eq _).trans he))

private theorem four_doubles_mir (A : Point) (ha : ValidPointRust A) :
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop0 A 0#i32 = ok R ∧
      ValidPointRust R ∧ toModelPoint R = doubleN Edwards.double 4 (toModelPoint A) := by
  obtain ⟨B, eb, hb, lb⟩ := rust_edwards_double_spec A ha
  obtain ⟨C, ec, hc, lc⟩ := rust_edwards_double_spec B hb
  obtain ⟨D, ed, hd, ld⟩ := rust_edwards_double_spec C hc
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_double_spec D hd
  refine ⟨R, ?_, hr, by rw [lr, ld, lc, lb]; rfl⟩
  unfold edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop0
  apply loop_next (double_step A B 0#i32 1#i32 (by decide) (signed_add_one _ _ (by decide) rfl) eb)
  apply loop_next (double_step B C 1#i32 2#i32 (by decide) (signed_add_one _ _ (by decide) rfl) ec)
  apply loop_next (double_step C D 2#i32 3#i32 (by decide) (signed_add_one _ _ (by decide) rfl) ed)
  apply loop_next (double_step D R 3#i32 4#i32 (by decide) (signed_add_one _ _ (by decide) rfl) er)
  apply loop_last
  simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop0.body, lt_irrefl, ite_false]

private def modelWindow (P A : Edwards.Coords) (digit : Nat) : Edwards.Coords :=
  Edwards.add (doubleN Edwards.double 4 A) (scalarAction digit P)

private def modelByte (b : U8) : UInt8 := ⟨b.bv⟩

private def byteStep (P A : Edwards.Coords) (b : UInt8) : Edwards.Coords :=
  modelWindow P (modelWindow P A (highNibble b)) (lowNibble b)

private theorem window_step_mir (P I A : Point) (table : Array Point 16#usize)
    (ht : TableMatches P table 16) (hi : ValidPointRust I)
    (ha : ValidPointRust A) (digits : Array U8 2#usize) (w j : Usize) (hw : w.val < 2)
    (hj : w + 1#usize = ok j) (hd : digits[w.val]!.val < 16) :
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop1_loop0.body I table digits A w = ok (cont (R, j)) ∧
      ValidPointRust R ∧ toModelPoint R = modelWindow (toModelPoint P) (toModelPoint A) digits[w.val]!.val := by
  let digit := digits[w.val]!
  obtain ⟨D, ed, hv, ld⟩ := four_doubles_mir A ha
  obtain ⟨B, eb, hb, lb⟩ := scan_table_mir P I table ht digit 0#usize (by decide) I hi (by simp)
  obtain ⟨R, er, hr, lr⟩ := rust_edwards_add_spec D B hv hb
  refine ⟨R, ?_, hr, ?_⟩
  · simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0.body, show w < 2#usize from hw,
      ite_true, index_ok digits w hw, bind_ok, ed, lift,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
      core.iter.traits.iterator.Iterator.enumerate.trait_default,
      core.iter.traits.iterator.Iterator.enumerate.default]
    change (do
      let m ← edwards.EdwardsPoint.mul_scalar_loop1_loop0_loop1 (tableIter table 0#usize) digit I
      let r ← edwards.EdwardsPoint.add D m
      let w' ← w + 1#usize
      ok (cont (r, w'))) = _
    simp only [eb, bind_tc_ok, er, hj]
  · rw [lr, ld, lb, ite_eq_left hd]
    rfl

private def shrByte (b : U8) (n : Nat) : U8 := ⟨b.bv.ushiftRight n⟩

private theorem shr_byte_mir (b : U8) (n : I32) (h₀ : 0 ≤ n.val) (h₈ : n.toNat < 8) :
    b >>> n = ok (shrByte b n.toNat) := by
  change UScalar.shiftRight_IScalar b n = _
  simp only [UScalar.shiftRight_IScalar, h₀, ite_true, UScalar.shiftRight,
    UScalarTy.U8_numBits_eq, h₈, shrByte]

private theorem shr_byte_val (b : U8) (n : Nat) :
    (shrByte b n).val = b.val / 2^n := by
  change (b.bv >>> n).toNat = b.bv.toNat / 2^n
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem byte_step_mir (P I A : Point) (table : Array Point 16#usize)
    (ht : TableMatches P table 16) (hi : ValidPointRust I)
    (ha : ValidPointRust A) (b : U8) :
    let digits := Array.make 2#usize [shrByte b 4, b &&& 15#u8]
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop1_loop0 I table A digits 0#usize = ok R ∧
      ValidPointRust R ∧ toModelPoint R =
        byteStep (toModelPoint P) (toModelPoint A) (modelByte b) := by
  let digits := Array.make 2#usize [shrByte b 4, b &&& 15#u8]
  have hh : digits[0]!.val = highNibble (modelByte b) := by
    change (shrByte b 4).val = _
    rw [shr_byte_val, highNibble_eq]
    rfl
  have hl : digits[1]!.val = lowNibble (modelByte b) := by
    change (b &&& 15#u8).val = _
    rw [lowNibble_eq]
    exact Nat.and_two_pow_sub_one_eq_mod b.val 4
  obtain ⟨B, eb, hb, lb⟩ := window_step_mir P I A table ht hi ha digits
    0#usize 1#usize (by decide) (next_index _ _ (by decide)) (by change digits[0]!.val < 16; rw [hh]; exact highNibble_lt _)
  obtain ⟨R, er, hr, lr⟩ := window_step_mir P I B table ht hi hb digits
    1#usize 2#usize (by decide) (next_index _ _ (by decide)) (by change digits[1]!.val < 16; rw [hl]; exact lowNibble_lt _)
  refine ⟨R, ?_, hr, ?_⟩
  · apply loop_next eb
    apply loop_next er
    apply loop_last
    simp only [edwards.EdwardsPoint.mul_scalar_loop1_loop0.body, lt_irrefl, ite_false]
  · rw [lr, lb]
    change modelWindow _ (modelWindow _ _ digits[0]!.val) digits[1]!.val = _
    rw [hh, hl]
    rfl

set_option maxRecDepth 1536 in
private theorem fold_bytes_mir (P I A : Point) (table : Array Point 16#usize)
    (ht : TableMatches P table 16) (hi : ValidPointRust I)
    (ha : ValidPointRust A) (it : core.slice.iter.Iter U8) (hit : it.i = 0) :
    ∃ R, edwards.EdwardsPoint.mul_scalar_loop1 I it table A = ok R ∧ ValidPointRust R ∧
      toModelPoint R = (it.slice.val.map modelByte).reverse.foldl
        (byteStep (toModelPoint P)) (toModelPoint A) := by
  generalize hlen : it.slice.val.length = len
  induction len using Nat.strongRecOn generalizing A it with
  | ind len ih =>
    by_cases h : it.i < it.slice.val.length
    · let n := it.slice.val.length - 1
      let b := it.slice[n]'(by dsimp [n]; omega)
      have bound : (it.slice.val.take n).length ≤ Usize.max := by
        rw [List.length_take]
        exact Nat.le_trans (Nat.min_le_right ..) it.slice.property
      let remaining := Slice.from (it.slice.val.take n) bound
      let rest : core.slice.iter.Iter U8 := { it with slice := remaining }
      have rest_value : rest.slice.val = it.slice.val.take n := Slice.from_val _ _
      have en : core.slice.iter.IteratorSliceIter.next_back it = ok (some b, rest) := by
        simp only [core.slice.iter.IteratorSliceIter.next_back, dite_eq_left h, b, rest, remaining, n]
      obtain ⟨B, eb, hb, lb⟩ := byte_step_mir P I A table ht hi ha b
      have short : rest.slice.val.length < len := by
        rw [rest_value, List.length_take, ← hlen]
        dsimp only [n]
        omega
      obtain ⟨R, er, hr, lr⟩ := ih _ short B hb rest hit rfl
      have step : edwards.EdwardsPoint.mul_scalar_loop1.body I table it A = ok (cont (rest, B)) := by
        rw [edwards.EdwardsPoint.mul_scalar_loop1.body, en, bind_ok]
        change Std.bind (b >>> 4#i32) (fun high =>
          Std.bind (lift (b &&& 15#u8)) (fun low =>
            Std.bind (edwards.EdwardsPoint.mul_scalar_loop1_loop0 I table A
              (Array.make 2#usize [high, low]) 0#usize) (fun R => ok (cont (rest, R))))) = _
        have es : b >>> 4#i32 = ok (shrByte b 4) :=
          shr_byte_mir b 4#i32 (by decide) (by decide)
        simp only [es, lift, bind_ok, eb]
      have split_bytes : rest.slice.val ++ [b] = it.slice.val := by
        rw [rest_value]
        have hne : it.slice.val ≠ [] := by
          intro e
          rw [e] at h
          exact (Nat.not_lt_zero _ h)
        have el : b = it.slice.val.getLast hne := by
          exact (Slice.getElem_Nat_eq _ n (by dsimp [n]; omega)).trans
            (List.getLast_eq_getElem hne).symm
        rw [el]
        exact List.take_append_getLast _ hne
      refine ⟨R, loop_next step er, hr, ?_⟩
      rw [← split_bytes, List.map_append, List.reverse_append]
      simpa only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.foldl_cons, List.cons_append, lb] using lr
    · have hempty : it.slice.val = [] := List.length_eq_zero_iff.mp (by omega)
      have en : core.slice.iter.IteratorSliceIter.next_back it = ok (none, it) := by
        rw [core.slice.iter.IteratorSliceIter.next_back, dite_eq_right h]
      have stop : edwards.EdwardsPoint.mul_scalar_loop1.body I table it A = ok (done A) := by
        simp only [edwards.EdwardsPoint.mul_scalar_loop1.body, en, bind_ok]
        rfl
      refine ⟨A, loop_last stop, ha, ?_⟩
      simp only [hempty, List.map_nil, List.reverse_nil, List.foldl_nil]

open Edwards (Coords add double identity add_complete double_complete double_eq_add_self
  scalarAction_onCurve scalarAction_add add_projEq_compat projEq_trans projEq_symm projEq_refl
  identity_onCurve)

private theorem doubleN_spec {P A : Coords} {m : Nat} (hp : OnCurve P)
    (hA : OnCurve A) (he : ProjEq A (scalarAction m P)) (n : Nat) :
    OnCurve (doubleN double n A) ∧
      ProjEq (doubleN double n A) (scalarAction (2^n*m) P) := by
  induction n with
  | zero => simpa only [Nat.pow_zero, Nat.one_mul, doubleN] using And.intro hA he
  | succ n ih =>
    let k := 2^n*m
    have hk := scalarAction_onCurve k hp
    have ha := add_projEq_compat ih.1 hk ih.1 hk ih.2 ih.2
    have hs := projEq_trans (add_complete ih.1 ih.1) (double_eq_add_self ih.1) ha
    have h := projEq_trans (add_complete hk hk) hs (projEq_symm (scalarAction_add k k hp))
    have hk' : 2^(n+1)*m = k+k := by
      dsimp only [k]
      rw [Nat.pow_succ, Nat.mul_comm (2^n) 2, Nat.two_mul, Nat.add_mul]
    exact ⟨double_complete ih.1, hk'.symm ▸ h⟩

/-- A window extends the scalar prefix from `m` to `16*m + digit`. -/
private theorem windowStep_spec {P A : Coords} {m digit : Nat}
    (hp : OnCurve P) (hA : OnCurve A) (he : ProjEq A (scalarAction m P)) :
    let out := modelWindow P A digit
    OnCurve out ∧ ProjEq out (scalarAction (16*m+digit) P) := by
  have hdbl := doubleN_spec hp hA he 4
  have hm := scalarAction_onCurve (16*m) hp
  have hDigit := scalarAction_onCurve digit hp
  simp only [modelWindow]
  refine ⟨add_complete hdbl.1 hDigit, projEq_trans (add_complete hm hDigit) ?_ ?_⟩
  · exact add_projEq_compat hdbl.1 hm hDigit hDigit hdbl.2 (projEq_refl _)
  · exact projEq_symm (scalarAction_add (16*m) digit hp)

private theorem byteStep_spec {P A : Coords} {m : Nat} (hp : OnCurve P)
    (hA : OnCurve A) (he : ProjEq A (scalarAction m P)) (b : UInt8) :
    let out := byteStep P A b
    OnCurve out ∧ ProjEq out (scalarAction (b.toNat+256*m) P) := by
  have h := windowStep_spec (digit := highNibble b) hp hA he
  have h' := windowStep_spec (digit := lowNibble b) hp h.1 h.2
  have hvalue : 16*(16*m + highNibble b) + lowNibble b = b.toNat + 256*m := by
    rw [highNibble_eq, lowNibble_eq]
    omega
  rw [hvalue] at h'
  exact h'

private theorem runWindows_spec {P : Coords} (hp : OnCurve P) (bytes : List UInt8) :
    let out := bytes.reverse.foldl (byteStep P) identity
    OnCurve out ∧ ProjEq out (scalarAction (leBytesList bytes) P) := by
  induction bytes with
  | nil => exact ⟨identity_onCurve, projEq_refl _⟩
  | cons b bytes ih =>
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons,
      List.foldl_nil, leBytesList]
    exact byteStep_spec hp ih.1 ih.2 b

private theorem mapped_bytes_value (xs : List U8) :
    leBytesList (xs.map modelByte) = ScalarCompleteProofs.decodeBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, leBytesList, ScalarCompleteProofs.decodeBytes, ih]
    rfl

theorem rust_edwards_mul_scalar_spec (P : Point) (s : scalar.Scalar)
    (hp : OnCurveRust P) (_hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_scalar P s = ok R ∧ OnCurveRust R ∧
      ProjEq (toModelPoint R) (scalarAction (ScalarProofs.toNatRust s) (toModelPoint P)) := by
  obtain ⟨I, ei, hi, li⟩ := rust_edwards_identity_spec
  obtain ⟨table, et, ht⟩ := build_table_mir P hp.1 (Array.repeat 16#usize I)
    1#usize (by decide) (by decide) (by
      intro k hk
      have : k = 0 := by change k < 1 at hk; omega
      subst k
      rw [read_repeat _ _ (by decide)]
      exact ⟨hi.1, li⟩)
  obtain ⟨bs, ebs, hbs⟩ := rust_scalar_to_bytes_spec s
  obtain ⟨R, er, hv, lr⟩ := fold_bytes_mir P I I table ht hi.1 hi.1 ⟨bs.to_slice, 0⟩ rfl
  obtain ⟨_, eclear⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    edwards.EdwardsPoint.Insts.ZeroizeZeroize
    (fun A => ⟨I, (rust_edwards_zeroize_spec A).trans ei⟩) table
  have model := runWindows_spec hp.2 (bs.val.map modelByte)
  change toModelPoint R = (bs.to_slice.val.map modelByte).reverse.foldl
    (byteStep (toModelPoint P)) (toModelPoint I) at lr
  rw [Array.val_to_slice, li] at lr
  rw [← lr] at model
  have value : leBytesList (bs.val.map modelByte) = ScalarProofs.toNatRust s := by
    rw [mapped_bytes_value, ScalarCompleteProofs.decodeBytes_digits, Array.property]
    exact hbs
  refine ⟨R, ?_, ⟨hv, model.1⟩, value ▸ model.2⟩
  simp only [edwards.EdwardsPoint.mul_scalar, ei, bind_ok, et, ebs,
    zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    lift, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, er, eclear]

/-! ### Decompression -/

theorem canonical_field_decode (bs : Array U8 56#usize) :
    ∃ y, FieldElement.from_bytes_canonical bs =
        ok ⟨y, choiceByte (decide (bytesToNat bs < p))⟩ ∧
      ValidRust y ∧ toField y = residue (bytesToNat bs) := by
  obtain ⟨y, ey, hy, ly⟩ := rust_from_bytes_mod_p_spec bs
  obtain ⟨r, c, ec, _, hc, hbit, _⟩ := subtract_modulus_spec y hy
  have flag : c = choiceByte (decide (bytesToNat bs < p)) := by
    rw [ly] at hc
    by_cases h : bytesToNat bs < p
    · simp only [h, decide_true, choiceByte, ite_true]
      exact hc.mpr h
    · simp only [h, decide_false, choiceByte, Bool.false_eq_true, ite_false]
      exact hbit.resolve_right (fun e => h (hc.mp e))
  exact ⟨y, by simp only [FieldElement.from_bytes_canonical, ey, ec, bind_ok,
    subtle.CtOption.new, flag]; rfl, hy, by rw [toField, ly]⟩

theorem select_field_bit (a b : FieldElement) (ha : FieldProofs.ValidRust a)
    (hb : FieldProofs.ValidRust b) (c : Bool) :
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b (choiceByte c) =
      ok (if c then b else a) := by
  cases c
  · obtain ⟨r, e, _, h, _⟩ := rust_conditional_select_spec a b 0#u8 ha hb
    exact e.trans (congrArg ok (h rfl))
  · obtain ⟨r, e, _, _, h⟩ := rust_conditional_select_spec a b 1#u8 ha hb
    exact e.trans (congrArg ok (h rfl))

theorem unwrap_field_bit (a : FieldElement) (ha : FieldProofs.ValidRust a) (c : Bool) :
    subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable
      ⟨a, choiceByte c⟩ FieldElement.ZERO = ok (if c then a else FieldElement.ZERO) := by
  simp only [subtle.CtOption.unwrap_or]
  exact select_field_bit FieldElement.ZERO a rust_zero_valid ha c

theorem choiceByte_and (a b : Bool) :
    choiceByte a &&& choiceByte b = choiceByte (a && b) := by cases a <;> cases b <;> rfl

theorem choiceByte_not (a : Bool) :
    1#u8 ^^^ (choiceByte a &&& 1#u8) = choiceByte (!a) := by cases a <;> rfl

theorem choiceByte_one (a : Bool) : choiceByte a = 1#u8 ↔ a = true := by
  cases a <;> decide

theorem choiceByte_bit (b : Bool) : choiceByte b = 0#u8 ∨ choiceByte b = 1#u8 := by
  cases b <;> decide

theorem choiceByte_beq (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    choiceByte (c == 1#u8) = c := by
  rcases hc with rfl | rfl <;> rfl

private theorem choiceByte_decide (P : Prop) [Decidable P] :
    choiceByte (decide P) = if P then 1#u8 else 0#u8 := by
  by_cases h : P <;> simp [choiceByte, h]

private theorem header_low (b : U8) : (b &&& 127#u8) = 0#u8 ↔ b.val % 128 = 0 := by
  rw [← show (b &&& 127#u8).val = b.val % 128 from Nat.and_two_pow_sub_one_eq_mod b.val 7]
  exact ⟨congrArg UScalar.val, fun h => UScalar.eq_of_val_eq (show _ = (0#u8).val from h)⟩

private theorem header_bit (b : U8) :
    shrByte b 7 = choiceByte (decide (128 ≤ b.val)) := by
  apply UScalar.eq_of_val_eq
  rw [shr_byte_val]
  have hb : b.val < 256 := b.bv.isLt
  by_cases h : 128 ≤ b.val
  · simp only [choiceByte, h, decide_true, ite_true]
    change b.val / 128 = 1
    omega
  · simp only [choiceByte, h, decide_false, Bool.false_eq_true, ite_false]
    change b.val / 128 = 0
    omega

private theorem model_header_sign (b : U8) (h : b.val % 128 = 0) :
    (modelByte b == 128) = decide (128 ≤ b.val) := by
  have hb : b.val < 256 := b.bv.isLt
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq, ← UInt8.toNat_inj]
  change b.val = 128 ↔ 128 ≤ b.val
  omega

theorem payload_match (bs : Array U8 57#usize) (ys : Array U8 56#usize)
    (h : ∀ k < 56, ys[k]! = bs[k]!) : toByteVector ys = (toModelBytes bs).pop := by
  apply Vector.ext
  intro i hi
  apply UInt8.toNat_inj.mp
  rw [vector_byte _ _ hi, Vector.getElem_pop, modelBytes_at _ _ (by omega), h i hi]
  rfl

private theorem model_header_valid (b : U8) :
    (modelByte b = 0 ∨ modelByte b = 128) ↔ b.val % 128 = 0 := by
  simp only [← UInt8.toNat_inj]
  change (b.val = 0 ∨ b.val = 128) ↔ b.val % 128 = 0
  have hb : b.val < 256 := b.bv.isLt
  omega

attribute [local irreducible] sqrtRatioM1 toField ValidRust

private def recover (y : F) := sqrtRatioM1 (y^2-1) (d*y^2-1)

private theorem decode_with_flags (b : Vector UInt8 57) (P : Edwards.Coords)
    (header canon square zero top : Bool)
    (hh : (b.back = 0 ∨ b.back = 128) ↔ header = true)
    (hc : leBytes b.pop < p ↔ canon = true)
    (model : header = true → canon = true →
      let y := residue (leBytes b.pop)
      let root := recover y
      (b.back == 128) = top ∧ root.1 = square ∧ (root.2 == 0) = zero ∧
      P = Edwards.affine (if top then -root.2 else root.2) y) :
    (if header && canon && square && !(zero && top) then some P else none) =
      Edwards.decompress b := by
  let y := residue (leBytes b.pop)
  let r := recover y
  let condition := leBytes b.pop < p ∧ (b.back = 0 ∨ b.back = 128) ∧ r.1 = true ∧
    ((b.back == 128) = false ∨ r.2 ≠ 0)
  change _ = (if condition then some (Edwards.affine (if b.back == 128 then -r.2 else r.2) y) else none)
  by_cases hhead : header = true
  · by_cases hcan : canon = true
    · obtain ⟨ht, hs, hz, hp⟩ := model hhead hcan
      have zero_iff : r.2 ≠ 0 ↔ zero = false := by
        rw [← hz]
        exact beq_eq_false_iff_ne.symm
      have hs' : r.1 = square := hs
      have test : (header && canon && square && !(zero && top)) = true ↔ condition := by
        unfold condition
        simp only [hh, hc, ht, hs', zero_iff, hhead, hcan, true_and, Bool.true_and,
          Bool.and_eq_true, Bool.not_eq_true']
        cases top <;> cases zero <;> simp
      refine ite_congr (propext test) (fun _ => ?_) (fun _ => rfl)
      rw [ht, hp]
    · have hn : ¬ condition := fun h => hcan (hc.mp h.1)
      rw [ite_eq_right hn]
      simp only [Bool.eq_false_iff.mpr hcan, Bool.and_false, Bool.false_and, Bool.false_eq_true, ite_false]
  · have hn : ¬ condition := fun h => hhead (hh.mp h.2.1)
    rw [ite_eq_right hn]
    simp only [Bool.eq_false_iff.mpr hhead, Bool.false_and, Bool.false_eq_true, ite_false]

private theorem decompress_matches (bs : Array U8 57#usize) :
    ∃ opt, edwards.CompressedEdwardsY.decompress bs = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        Edwards.decompress (toModelBytes bs) ∧
      ValidPointRust opt.value := by
  obtain ⟨ys, eys, hys⟩ := decompress_payload_loop bs
  obtain ⟨raw, eraw, hraw, lraw⟩ := canonical_field_decode ys
  let canon := decide (bytesToNat ys < p)
  let y := if canon then raw else FieldElement.ZERO
  have hy : FieldProofs.ValidRust y := by
    cases h : canon <;> simp only [y, h, Bool.false_eq_true, ite_false, ite_true]
    · exact rust_zero_valid
    · exact hraw
  obtain ⟨yy, eyy, hyy, lyy⟩ := rust_square_spec y hy
  obtain ⟨o, eo, ho, lo⟩ := rust_one_spec
  obtain ⟨u, eu, hu, lu⟩ := rust_sub_spec yy o hyy ho
  obtain ⟨k, ek, hk, lk⟩ := rust_mul_small_spec yy hyy 39081#u32
  obtain ⟨nk, enk, hnk, lnk⟩ := rust_neg_spec k hk
  obtain ⟨v, ev, hv, lv⟩ := rust_sub_spec nk o hnk ho
  obtain ⟨square, xp, eRoot, hxp, lRoot, squareBit⟩ := rust_sqrt_ratio_m1_spec u v hu hv
  obtain ⟨xn, exn, hxn, lxn⟩ := rust_neg_spec xp hxp
  let last := bs[56]!
  let top := decide (128 ≤ last.val)
  let header := decide (last.val % 128 = 0)
  let x := if top then xn else xp
  let zero := toField xp == 0
  let squareOK := (sqrtRatioM1 (toField u) (toField v)).1
  let accepted := header && canon && squareOK && !(zero && top)
  have fzero : FieldElement.is_zero xp = ok (choiceByte zero) := by
    simpa only [choiceByte, zero, beq_iff_eq] using rust_is_zero_spec xp hxp
  have eh : _root_.U8.Insts.SubtleConstantTimeEq.ct_eq (last &&& 127#u8) 0#u8 =
      ok (choiceByte header) := by
    rw [byte_ct_eq]
    change ok (if (last &&& 127#u8) = 0#u8 then 1#u8 else 0#u8) =
      ok (choiceByte (decide (last.val % 128 = 0)))
    rw [choiceByte_decide]
    by_cases h : last.val % 128 = 0
    · rw [ite_eq_left h, ite_eq_left ((header_low last).mpr h)]
    · rw [ite_eq_right h, ite_eq_right (fun e => h ((header_low last).mp e))]
  have es := select_field_bit xp xn hxp hxn top
  have fs : square = choiceByte squareOK :=
    (choiceByte_beq square squareBit).symm.trans (congrArg choiceByte (congrArg Prod.fst lRoot))
  have hx : ValidRust x := by
    unfold x
    split
    · exact hxn
    · exact hxp
  have hvalid := (rust_edwards_from_extended_spec x y o FieldElement.ZERO).2.2 hx hy ho
  let P : Point := ⟨x, y, o⟩
  let opt : subtle.CtOption Point := ⟨P, choiceByte accepted⟩
  have call : edwards.CompressedEdwardsY.decompress bs = ok opt := by
    rw [edwards.CompressedEdwardsY.decompress, eys, bind_ok]
    have elast : Array.index_usize bs 56#usize = ok last := index_ok bs 56#usize (by decide)
    have eUnwrap : subtle.CtOption.unwrap_or FieldElement.Insts.SubtleConditionallySelectable
        ⟨raw, choiceByte canon⟩ FieldElement.ZERO = ok y := unwrap_field_bit raw hraw canon
    change Std.bind (Array.index_usize bs 56#usize) _ = _
    rw [elast, bind_ok, eraw, bind_ok, subtle.CtOption.is_some, bind_ok, eUnwrap, bind_ok]
    simp only [eyy, eo, rust_sub_trait, eu, ek, rust_neg_trait, enk, ev, eRoot, bind_ok]
    have eShift : last >>> 7#i32 = ok (shrByte last 7) :=
      shr_byte_mir last 7#i32 (by decide) (by decide)
    have eTop : last >>> 7#i32 = ok (choiceByte top) := eShift.trans (congrArg ok (header_bit last))
    change Std.bind (last >>> 7#i32) _ = _
    simp only [eTop, bind_ok, subtle.Choice.Insts.CoreConvertFromU8.from, exn,
      es, eh, lift, fzero, fs, subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand,
      choiceByte_and, subtle.Choice.Insts.CoreOpsBitNotChoice.not, choiceByte_not, subtle.CtOption.new]
    rfl
  have bit := choiceByte_bit accepted
  have modelEq : (if accepted then some (toModelPoint P) else none) = Edwards.decompress (toModelBytes bs) := by
    let b := toModelBytes bs
    have pay : leBytes b.pop = bytesToNat ys := by
      rw [← payload_match bs ys hys, leBytes_toByteVector]
    have tail : b.back = modelByte last := by
      rw [Vector.back_eq_getElem]
      exact UInt8.toNat_inj.mp (modelBytes_at bs 56 (by decide))
    have hHeader : (b.back = 0 ∨ b.back = 128) ↔ last.val % 128 = 0 := by
      rw [tail, model_header_valid]
    have hCanon : leBytes b.pop < p ↔ canon = true := by
      rw [pay, show canon = decide (bytesToNat ys < p) from rfl, decide_eq_true_eq]
    have hHdr : (b.back = 0 ∨ b.back = 128) ↔ header = true :=
      hHeader.trans ⟨decide_eq_true, of_decide_eq_true⟩
    refine decode_with_flags b (toModelPoint P) header canon squareOK zero top hHdr hCanon ?_
    intro hhead hcan
    have hs : (b.back == 128) = top := by
      rw [tail]
      exact model_header_sign last (of_decide_eq_true hhead)
    have hy' : toField y = residue (leBytes b.pop) := by
      simp only [y, hcan, ite_true, lraw, pay]
    have hroot : sqrtRatioM1 (toField u) (toField v) = recover (residue (leBytes b.pop)) := by
      have prod (a : F) : -(a * residue (39081#u32).val) = d*a := by
        rw [show residue (39081#u32).val = (39081 : F) from rfl]
        unfold d
        clear * - a
        grobner
      rw [lu, lv, lnk, lk, lyy, hy', lo, prod]
      rfl
    have hsq : squareOK = (recover (residue (leBytes b.pop))).1 := congrArg Prod.fst hroot
    have hxp' : toField xp = (recover (residue (leBytes b.pop))).2 := (congrArg Prod.snd lRoot).trans
      (congrArg Prod.snd hroot)
    refine ⟨hs, hsq.symm, congrArg (· == 0) hxp'.symm, ?_⟩
    change toModelPoint ⟨x, y, o⟩ =
      Edwards.affine (if top then -(recover (residue (leBytes b.pop))).2
        else (recover (residue (leBytes b.pop))).2) (residue (leBytes b.pop))
    rw [← hxp']
    cases ht : top <;> simp only [toModelPoint, Edwards.affine, x, ht, Bool.false_eq_true,
      ite_false, ite_true, hy', lo, lxn]
  have compare : (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
      Edwards.decompress (toModelBytes bs) := by
    simp only [opt, choiceByte_one]
    exact modelEq
  exact ⟨opt, call, bit, compare, hvalid⟩

/-- The first 56 bytes interpreted as an unsigned little-endian y coordinate. -/
def edwardsY (bs : Array U8 57#usize) : Nat :=
  leBytes (toModelBytes bs).pop

/-- The RFC 8032 acceptance conditions with the denominator cleared. -/
def CanonicalEdwardsEncoding (bs : Array U8 57#usize) : Prop :=
  let y := Fin.ofNat p (edwardsY bs)
  edwardsY bs < p ∧ bs[56]!.val % 128 = 0 ∧
    ∃ x : Fin p, ((-39081 : Fin p) * y^2 - 1) * x^2 = y^2 - 1 ∧
      (x = 0 → bs[56]!.val = 0)

private theorem exists_ite_some {α : Type} (condition : Prop) [Decidable condition] (value : α) :
    (∃ x, (if condition then some value else none) = some x) ↔ condition := by
  by_cases h : condition <;> simp [h]

private theorem model_acceptance (bs : Array U8 57#usize) :
    (∃ P, Edwards.decompress (toModelBytes bs) = some P) ↔ CanonicalEdwardsEncoding bs := by
  let b := toModelBytes bs
  let last := bs[56]!
  let y := residue (edwardsY bs)
  let r := recover y
  have tail : b.back = modelByte last := by
    rw [Vector.back_eq_getElem]
    exact UInt8.toNat_inj.mp (modelBytes_at bs 56 (by decide))
  have header : (b.back = 0 ∨ b.back = 128) ↔ last.val % 128 = 0 := by
    rw [tail, model_header_valid]
  have sign (hh : last.val % 128 = 0) : (b.back == 128) = false ↔ last.val = 0 := by
    rw [tail, model_header_sign last hh, decide_eq_false_iff_not]
    have hb := last.bv.isLt
    change last.val < 256 at hb
    omega
  have accept :
      (∃ P, Edwards.decompress b = some P) ↔
        edwardsY bs < p ∧ (b.back = 0 ∨ b.back = 128) ∧ r.1 = true ∧
          ((b.back == 128) = false ∨ r.2 ≠ 0) := by
    exact exists_ite_some _ (Edwards.affine (if b.back == 128 then -r.2 else r.2) y)
  rw [accept, header]
  have ratio : r.1 = true ↔ (d*y^2-1)*r.2^2 = y^2-1 := PrimeP.ratio_ok _ _
  constructor
  · rintro ⟨can, hdr, sq, nz⟩
    refine ⟨can, hdr, r.2, ratio.mp sq, fun hz => (sign hdr).mp ?_⟩
    exact nz.resolve_right (fun hn => hn hz)
  · rintro ⟨can, hdr, x, hx, xzero⟩
    have sq : r.1 = true := PrimeP.ratio_accepts_square hx
    refine ⟨can, hdr, sq, ?_⟩
    by_cases hz : r.2 = 0
    · left
      apply (sign hdr).mpr
      apply xzero
      have ne : d*y^2-1 ≠ 0 := by
        have h := Edwards.no_scaled_square y 1
        simp only [show (1 : F)^2 = 1 by decide, Lean.Grind.Semiring.mul_one] at h
        intro e
        apply h
        clear * - e
        grobner
      have product : (d*y^2-1)*x^2 = 0 := by
        calc
          _ = (d*y^2-1)*r.2^2 := hx.trans (ratio.mp sq).symm
          _ = 0 := by
            rw [hz, show (0 : F)^2 = 0 by decide]
            exact Lean.Grind.Semiring.mul_zero (d*y^2-1)
      exact Classical.byContradiction fun h => PrimeP.sq_ne h ((PrimeP.zero_product product).resolve_left ne)
    · exact Or.inr hz

theorem rust_edwards_decompress_spec (bs : Array U8 57#usize) :
    ∃ opt, edwards.CompressedEdwardsY.decompress bs = ok opt ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (if opt.flag = 1#u8 then some (toModelPoint opt.value) else none) =
        Edwards.decompress (toModelBytes bs) ∧
      (opt.flag = 1#u8 ↔ CanonicalEdwardsEncoding bs) ∧
      (opt.flag = 1#u8 → OnCurveRust opt.value ∧ edwards.EdwardsPoint.compress opt.value = ok bs) := by
  obtain ⟨opt, e, bit, matchModel, hv⟩ := decompress_matches bs
  refine ⟨opt, e, bit, matchModel, ?_, ?_⟩
  · rw [← model_acceptance bs, ← matchModel]
    by_cases h : opt.flag = 1#u8 <;> simp [h]
  · intro h
    have accepted : Edwards.decompress (toModelBytes bs) = some (toModelPoint opt.value) := by
      simpa only [h, ite_true] using matchModel.symm
    have on := onCurveRust hv (Edwards.decompress_onCurve accepted)
    obtain ⟨out, eout, hout⟩ := rust_edwards_compress_spec opt.value on
    have ebs : out = bs := modelBytes_injective (hout.trans (Edwards.compress_decompress accepted))
    exact ⟨on, ebs ▸ eout⟩


end Curve448Core.EdwardsProofs
