import Curve448Core.ContractBridge

/-! # Curve448 soundness contract

Each `= ok` assertion concerns a function extracted from Rust MIR. A
`validField`, `validScalar`, `onEdwardsCurve`, or `validDecaf` premise states
the input representation invariant. Byte parsers and X448 take arbitrary bytes.
-/

open Aeneas Aeneas.Std Result curve448
open scoped BigOperators

namespace Curve448Core.SoundnessContract

set_option Elab.async false

set_option exponentiation.threshold 512 in
def p : Nat := 2 ^ 448 - 2 ^ 224 - 1

set_option exponentiation.threshold 512 in
def q : Nat := 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885

set_option exponentiation.threshold 512

def leBytes {n : Usize} (bs : Array U8 n) : Nat :=
  ∑ i ∈ Finset.range n.val, bs[i]!.val * 256 ^ i

def fieldVal (a : field.FieldElement) : Nat :=
  ∑ i ∈ Finset.range 8, a[i]!.val * 2 ^ (56 * i)

def validField (a : field.FieldElement) : Prop := ∀ i < 8, a[i]!.val < 2 ^ 56

def scalarVal (s : scalar.Scalar) : Nat :=
  ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i)

def validScalar (s : scalar.Scalar) : Prop := scalarVal s < q

def onEdwardsCurve (P : edwards.EdwardsPoint) : Prop :=
  validField P.x ∧ validField P.y ∧ validField P.z ∧ fieldVal P.z % p ≠ 0 ∧
    ((fieldVal P.x ^ 2 + fieldVal P.y ^ 2) * fieldVal P.z ^ 2 +
      39081 * fieldVal P.x ^ 2 * fieldVal P.y ^ 2) % p = fieldVal P.z ^ 4 % p

def edwardsEq (P Q : edwards.EdwardsPoint) : Prop :=
  (fieldVal P.x * fieldVal Q.z) % p = (fieldVal Q.x * fieldVal P.z) % p ∧
  (fieldVal P.y * fieldVal Q.z) % p = (fieldVal Q.y * fieldVal P.z) % p

def decafEq (P Q : decaf.DecafPoint) : Prop :=
  (fieldVal P.x * fieldVal Q.y) % p = (fieldVal P.y * fieldVal Q.x) % p

def validDecaf (P : decaf.DecafPoint) : Prop :=
  onEdwardsCurve P ∧ ∃ R : edwards.EdwardsPoint, onEdwardsCurve R ∧
    ∃ D, edwards.EdwardsPoint.double R = ok D ∧ decafEq P D

local instance : NeZero p := ⟨Nat.ne_of_gt Curve448Math.p_pos⟩

theorem field_modulus_prime : ∀ k, 1 < k → k < p → ¬ k ∣ p :=
  Curve448Math.PrimeP.p_prime
theorem subgroup_order_prime : ∀ k, 1 < k → k < q → ¬ k ∣ q :=
  Curve448Math.PrimeQ.q_prime

open ContractBridge

private theorem field_p_eq : Curve448Math.p = p := Curve448Math.p_eq_goldilocks

private theorem valid_scalar (s : scalar.Scalar) : ScalarProofs.ValidRust s ↔ validScalar s := by
  simp only [ScalarProofs.ValidRust, validScalar, scalar_sum, scalarVal]
  rfl

private theorem on_curve_iff (P : edwards.EdwardsPoint) : EdwardsProofs.OnCurveRust P ↔ onEdwardsCurve P := by
  simpa only [field_valid, field_sum] using! on_curve P

private theorem decaf_eq_iff (P Q : decaf.DecafPoint) :
    Curve448Math.Decaf.DecafEq (EdwardsProofs.toModelPoint P) (EdwardsProofs.toModelPoint Q) ↔ decafEq P Q := by
  simp only [Curve448Math.Decaf.DecafEq, EdwardsProofs.toModelPoint, FieldProofs.toField,
    ← Curve448Math.PrimeP.res_mul, Curve448Math.PrimeP.residue_eq, decafEq, field_sum, fieldVal,
    field_p_eq]

private theorem valid_decaf (P : decaf.DecafPoint) : DecafProofs.ValidDecafRust P ↔ validDecaf P := by
  simpa only [on_curve_iff, decaf_eq_iff] using! decaf_valid P

local macro "field_spec" t:term : tactic =>
  `(tactic| simpa only [FieldProofs.toField, ← Curve448Math.PrimeP.res_pow,
    ← Curve448Math.PrimeP.res_add, ← Curve448Math.PrimeP.res_mul, Curve448Math.PrimeP.residue_eq,
    ne_eq, residue_zero, residue_one, residue_neg_eq, residue_sub_eq,
    ContractBridge.field_valid, ContractBridge.field_sum, ContractBridge.field_bytes,
    ContractBridge.bytes_sum] using! $t)

local macro "scalar_spec" t:term : tactic =>
  `(tactic| simpa only [valid_scalar, ContractBridge.scalar_sum, ContractBridge.bytes_sum] using! $t)

/-! ## Field arithmetic modulo p -/

open field (FieldElement)
theorem field_add (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.add a b = ok r ∧ validField r ∧ fieldVal r % p = (fieldVal a + fieldVal b) % p := by
  field_spec (FieldProofs.rust_add_spec a b ((field_valid a).mpr ha) ((field_valid b).mpr hb))
theorem field_sub (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.sub a b = ok r ∧ validField r ∧ (fieldVal r + fieldVal b) % p = fieldVal a % p := by
  field_spec (FieldProofs.rust_sub_spec a b ((field_valid a).mpr ha) ((field_valid b).mpr hb))
theorem field_neg (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.neg a = ok r ∧ validField r ∧ (fieldVal r + fieldVal a) % p = 0 := by
  field_spec (FieldProofs.rust_neg_spec a ((field_valid a).mpr ha))
theorem field_mul (a b : FieldElement) (ha : validField a) (hb : validField b) :
    ∃ r, FieldElement.mul a b = ok r ∧ validField r ∧ fieldVal r % p = fieldVal a * fieldVal b % p := by
  field_spec (FieldProofs.rust_mul_spec a b ((field_valid a).mpr ha) ((field_valid b).mpr hb))
theorem field_square (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.square a = ok r ∧ validField r ∧ fieldVal r % p = fieldVal a ^ 2 % p := by
  field_spec (FieldProofs.rust_square_spec a ((field_valid a).mpr ha))

theorem field_invert (a : FieldElement) (ha : validField a) :
    ∃ r, FieldElement.invert a = ok r ∧ validField r ∧ fieldVal r % p = fieldVal a ^ (p - 2) % p ∧
      (fieldVal a % p ≠ 0 → fieldVal a * fieldVal r % p = 1) ∧ (fieldVal a % p = 0 → fieldVal r % p = 0) := by
  field_spec (FieldCompleteProofs.rust_invert_spec a ((field_valid a).mpr ha))
theorem field_batch_invert (inputs : Slice FieldElement)
    (hv : ∀ i < inputs.val.length, validField inputs.val[i]!) :
    ∃ out, FieldElement.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, validField out.val[i]!) ∧
      ∀ i < inputs.val.length,
        (fieldVal inputs.val[i]! % p = 0 → fieldVal out.val[i]! % p = 0) ∧
        (fieldVal inputs.val[i]! % p ≠ 0 → (fieldVal inputs.val[i]! * fieldVal out.val[i]!) % p = 1) := by
  obtain ⟨out, e, len, valid, invert⟩ := FieldCompleteProofs.rust_batch_invert_spec inputs
    (fun i hi => (field_valid _).mpr (hv i hi))
  refine ⟨out, e, len, valid, fun i hi => ?_⟩
  have field_zero (a : FieldElement) : FieldProofs.toField a = 0 ↔ fieldVal a % p = 0 := by
    change Curve448Math.PrimeP.residue (FieldProofs.toNatRust a) = 0 ↔ _
    rw [residue_zero, field_sum, field_p_eq]
    rfl
  have hInvert := invert i hi
  constructor
  · intro h
    rw [(field_zero _).mpr h, Curve448Math.PrimeP.inv_zero] at hInvert
    exact (field_zero _).mp hInvert
  · intro h
    have hInv := Curve448Math.PrimeP.inv_mul (fun hZero => h ((field_zero _).mp hZero))
    rw [← hInvert] at hInv
    simp only [FieldProofs.toField, ← Curve448Math.PrimeP.res_mul] at hInv
    have product := (residue_one _).mp hInv
    simpa only [field_sum, field_p_eq, fieldVal] using product

theorem field_sqrt_ratio_m1 (u v : FieldElement) (hu : validField u) (hv : validField v) :
    ∃ flag r, FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ validField r ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧ fieldVal r % p % 2 = 0 ∧
      (flag = 1#u8 → fieldVal v * fieldVal r ^ 2 % p = fieldVal u % p) ∧
      (flag = 1#u8 ↔ ∃ x : Nat, fieldVal v * x ^ 2 % p = fieldVal u % p) ∧
      (flag = 0#u8 → fieldVal v % p ≠ 0 → (fieldVal v * fieldVal r ^ 2 + fieldVal u) % p = 0) ∧
      (fieldVal u % p = 0 → flag = 1#u8 ∧ fieldVal r % p = 0) ∧
      (fieldVal v % p = 0 → fieldVal u % p ≠ 0 → flag = 0#u8 ∧ fieldVal r % p = 0) := by
  field_spec (field_sqrt_ratio u v ((field_valid u).mpr hu) ((field_valid v).mpr hv))

theorem field_from_bytes_mod_p (bs : Array U8 56#usize) :
    ∃ r, FieldElement.from_bytes_mod_p bs = ok r ∧ validField r ∧ fieldVal r % p = leBytes bs % p := by
  field_spec (from_bytes_mod_p bs)
theorem field_from_bytes_canonical (bs : Array U8 56#usize) :
    ∃ opt, FieldElement.from_bytes_canonical bs = ok opt ∧
      (opt.flag = 1#u8 ↔ leBytes bs < p) ∧
      (leBytes bs < p → validField opt.value ∧ fieldVal opt.value % p = leBytes bs) ∧
      validField opt.value ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  field_spec (FieldCompleteProofs.rust_from_bytes_canonical_spec bs)
theorem field_to_bytes (a : FieldElement) (ha : validField a) :
    ∃ bs, FieldElement.to_bytes a = ok bs ∧ leBytes bs = fieldVal a % p := by
  field_spec (ContractBridge.field_to_bytes a ((field_valid a).mpr ha))

theorem field_ct_eq (a b : FieldElement) (ha : validField a) (hb : validField b) :
    FieldElement.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if fieldVal a % p = fieldVal b % p then 1#u8 else 0#u8) := by
  field_spec (FieldCompleteProofs.rust_ct_eq_spec a b ((field_valid a).mpr ha) ((field_valid b).mpr hb))
theorem field_conditional_select (a b : FieldElement) (ha : validField a) (hb : validField b)
    (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b c =
      ok (if c = 1#u8 then b else a) := by
  obtain ⟨r, e, _, h0, h1⟩ := FieldCompleteProofs.rust_conditional_select_spec a b c ((field_valid a).mpr ha) ((field_valid b).mpr hb)
  rw [e]
  rcases hc with h | h
  · exact congrArg ok ((h0 h).trans (ite_eq_right (h.symm ▸ (by decide : (0#u8 : U8) ≠ 1#u8))).symm)
  · exact congrArg ok ((h1 h).trans (ite_eq_left h).symm)

/-! ## Scalar arithmetic modulo q -/

open scalar (Scalar)
open ScalarProofs (rust_scalar_add_spec rust_scalar_neg_spec rust_scalar_sub_spec)
open ScalarCompleteProofs (rust_scalar_bit_spec rust_scalar_ct_eq_spec
  rust_scalar_from_bytes_mod_order_114_spec rust_scalar_from_bytes_mod_order_spec
  rust_scalar_from_bytes_mod_order_wide_spec rust_scalar_from_canonical_bytes_spec
  rust_scalar_invert_spec rust_scalar_to_bytes_spec)

theorem scalar_add (a b : Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, Scalar.add a b = ok r ∧ validScalar r ∧ scalarVal r = (scalarVal a + scalarVal b) % q := by
  scalar_spec (rust_scalar_add_spec ((valid_scalar a).mpr ha) ((valid_scalar b).mpr hb))
theorem scalar_sub (a b : Scalar) (ha : validScalar a) (hb : validScalar b) :
    ∃ r, Scalar.sub a b = ok r ∧ validScalar r ∧ (scalarVal r + scalarVal b) % q = scalarVal a % q := by
  scalar_spec (rust_scalar_sub_spec ((valid_scalar a).mpr ha) ((valid_scalar b).mpr hb))
theorem scalar_neg (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.neg a = ok r ∧ validScalar r ∧ (scalarVal r + scalarVal a) % q = 0 := by
  scalar_spec (rust_scalar_neg_spec ((valid_scalar a).mpr ha))
theorem scalar_mul (a b : Scalar) :
    ∃ r, Scalar.mul a b = ok r ∧ validScalar r ∧ scalarVal r = scalarVal a * scalarVal b % q := by
  scalar_spec (scalar_mul_raw a b)

theorem scalar_invert (a : Scalar) (ha : validScalar a) :
    ∃ r, Scalar.invert a = ok r ∧ validScalar r ∧ scalarVal r = scalarVal a ^ (q - 2) % q ∧
      (scalarVal a ≠ 0 → scalarVal a * scalarVal r % q = 1) ∧ (scalarVal a = 0 → scalarVal r = 0) := by
  scalar_spec (rust_scalar_invert_spec ((valid_scalar a).mpr ha))

theorem scalar_from_canonical_bytes (bs : Array U8 56#usize) :
    ∃ opt, Scalar.from_canonical_bytes bs = ok opt ∧
      (opt.flag = 1#u8 ↔ leBytes bs < q) ∧ validScalar opt.value ∧
      (leBytes bs < q → scalarVal opt.value = leBytes bs) ∧
      (q ≤ leBytes bs → scalarVal opt.value = 0) ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  scalar_spec (rust_scalar_from_canonical_bytes_spec bs)
theorem scalar_from_bytes_mod_order (bs : Array U8 56#usize) :
    ∃ r, Scalar.from_bytes_mod_order bs = ok r ∧ validScalar r ∧ scalarVal r = leBytes bs % q := by
  scalar_spec (rust_scalar_from_bytes_mod_order_spec bs)
theorem scalar_from_bytes_mod_order_wide (bs : Array U8 112#usize) :
    ∃ r, Scalar.from_bytes_mod_order_wide bs = ok r ∧ validScalar r ∧ scalarVal r = leBytes bs % q := by
  scalar_spec (rust_scalar_from_bytes_mod_order_wide_spec bs)
theorem scalar_from_bytes_mod_order_114 (bs : Array U8 114#usize) :
    ∃ r, Scalar.from_bytes_mod_order_114 bs = ok r ∧ validScalar r ∧ scalarVal r = leBytes bs % q := by
  scalar_spec (rust_scalar_from_bytes_mod_order_114_spec bs)

theorem scalar_to_bytes (a : Scalar) :
    ∃ bs, Scalar.to_bytes a = ok bs ∧ leBytes bs = scalarVal a := by
  scalar_spec (rust_scalar_to_bytes_spec a)
theorem scalar_bit (a : Scalar) (i : Usize) :
    Scalar.bit a i = ok (if (scalarVal a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  scalar_spec (rust_scalar_bit_spec a i)
theorem scalar_ct_eq (a b : Scalar) :
    Scalar.Insts.SubtleConstantTimeEq.ct_eq a b = ok (if scalarVal a = scalarVal b then 1#u8 else 0#u8) := by
  scalar_spec (rust_scalar_ct_eq_spec a b)
theorem scalar_conditional_select (a b : Scalar) (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    Scalar.Insts.SubtleConditionallySelectable.conditional_select a b c =
      ok (if c = 1#u8 then b else a) :=
  scalar_select a b c hc

/-! ## X448 (RFC 7748) -/

open Curve448Math
local notation "Bytes56" => Array U8 56#usize

def clamp448 (k : Bytes56) : Bytes56 :=
  (k.set 0#usize (k[0]! &&& 0xfc#u8)).set 55#usize (k[55]! ||| 0x80#u8)

/-- Swap the two projective pairs while retaining the previous bit. -/
def x448Swap (b : Bool) (s : Ladder) : Ladder :=
  if b then (s.2.1, s.1, s.2.2) else s

/-- One RFC 7748 step on projective pairs, in the residue field `Fin p`. -/
def x448Round (u : Fin Curve448Math.p) (b : Bool) (s : Ladder) : Ladder :=
  let ((x₂, z₂), (x₃, z₃), _) := x448Swap (s.2.2 != b) s
  let a := x₂ + z₂
  let aa := a ^ 2
  let t := x₂ - z₂
  let bb := t ^ 2
  let e := aa - bb
  let da := (x₃ - z₃) * a
  let cb := (x₃ + z₃) * t
  ((aa * bb, e * (aa + e * 39081)), ((da + cb) ^ 2, u * (da - cb) ^ 2), b)

/-- Process the remaining bits from most significant to least significant. -/
def x448Rounds (u : Fin Curve448Math.p) (k : Nat) : Nat → Ladder → Ladder
  | 0, s => s
  | t + 1, s => x448Rounds u k t (x448Round u (k.testBit t) s)

def x448Output (s : Ladder) : Nat :=
  let r := x448Swap s.2.2 s
  (r.1.1 * r.1.2 ^ (p - 2)).val

def rfc7748 (k u : Bytes56) : Nat :=
  let x := Fin.ofNat Curve448Math.p (leBytes u)
  x448Output (x448Rounds x (leBytes (clamp448 k)) 448 ((1, 0), (x, 1), false))

private theorem x448_rounds_eq (u : Fin Curve448Math.p) (k n : Nat) (s : Ladder) :
    ladderRounds u k n s = x448Rounds u k n s := by
  induction n generalizing s with
  | zero => rfl
  | succ t ih => exact ih (ladderRound u (k.testBit t) s)

private theorem x448_output_eq (s : Ladder) : finishLadder s = x448Output s :=
  congrArg (fun m : Nat => let r := x448Swap s.2.2 s; (r.1.1 * r.1.2 ^ (m - 2)).val)
    Curve448Math.p_eq_goldilocks

attribute [local irreducible] ladderRounds x448Rounds finishLadder x448Output

private theorem rfc7748_eq (k u : Bytes56) : ladderOutput k u = rfc7748 k u := by
  simp only [ladderOutput, rfc7748, x448_rounds_eq, x448_output_eq, bytes_sum, clampedBytes,
    clamp448, leBytes, PrimeP.residue]

theorem x448_canonical_and_ladder (k u : Bytes56) :
    ∃ out, montgomery.x448 k u = ok out ∧ leBytes out < p ∧ leBytes out = rfc7748 k u := by
  simpa only [bytes_sum, rfc7748_eq] using! x448_ladder k u
theorem x448_main_curve_scalar_mul (k u : Bytes56) (v : Curve448Math.PrimeP.F)
    (hv : v ^ 2 = (Fin.ofNat Curve448Math.p (leBytes u)) ^ 3 +
      156326 * (Fin.ofNat Curve448Math.p (leBytes u)) ^ 2 +
      Fin.ofNat Curve448Math.p (leBytes u)) :
    ∃ out, montgomery.x448 k u = ok out ∧
      leBytes out = (Montgomery.mU (Montgomery.mMul (leBytes (clamp448 k))
        (.affine (Fin.ofNat Curve448Math.p (leBytes u)) v hv))).val := by
  have h : v ^ 2 = (Fin.ofNat Curve448Math.p (ScalarCompleteProofs.bytesToNat u)) ^ 3 +
      156326 * (Fin.ofNat Curve448Math.p (ScalarCompleteProofs.bytesToNat u)) ^ 2 +
      Fin.ofNat Curve448Math.p (ScalarCompleteProofs.bytesToNat u) := by
    simpa only [bytes_sum] using! hv
  simpa only [bytes_sum] using! x448_main_curve k u v h
theorem x448_base (k : Bytes56) :
    ∃ out, montgomery.x448_base k = ok out ∧ leBytes out < p ∧
      leBytes out = rfc7748 k ((Array.repeat 56#usize 0#u8).set 0#usize 5#u8) := by
  simpa only [bytes_sum, rfc7748_eq] using! x448_base_ladder k

theorem montgomery_mul_clamped (u k : Bytes56) :
    ∃ out, montgomery.MontgomeryPoint.mul_clamped u k = ok out ∧
      montgomery.x448 k u = ok out ∧ leBytes out < p ∧ leBytes out = rfc7748 k u := by
  obtain ⟨out, em, ex, _, _⟩ := MontgomeryProofs.rust_montgomery_point_mul_clamped_spec u k
  obtain ⟨out', ex', hp, hl⟩ := x448_canonical_and_ladder k u
  cases Result.ok_injective (ex.symm.trans ex')
  exact ⟨out, em, ex, hp, hl⟩

theorem diffie_hellman_all_zero_rejection (k u : Bytes56) :
    ∃ opt out, montgomery.diffie_hellman k u = ok opt ∧ montgomery.x448 k u = ok out ∧
      opt.value = out ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (opt.flag = 1#u8 ↔ out ≠ Array.repeat 56#usize 0#u8) :=
  dh_flag k u

/-! ## Edwards448 group law and RFC 8032 encoding

The coordinates below are in the residue field `Fin p`. The operation
`edMul n P` adds `P` to the identity `n` times. Point equality uses
cross-products, so the scale of a projective representative is immaterial.
-/

open edwards (EdwardsPoint)
open EdwardsProofs (toModelPoint)

def point (P : EdwardsPoint) : Coordinates :=
  ⟨Fin.ofNat p (fieldVal P.x), Fin.ofNat p (fieldVal P.y), Fin.ofNat p (fieldVal P.z)⟩

def identity : Coordinates := ⟨0, 1, 1⟩
def basepoint : Coordinates :=
  ⟨224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660, 1⟩

def edAdd (P Q : Coordinates) : Coordinates :=
  let a := P.z * Q.z
  let e := -(39081 : Fin Curve448Math.p) * P.x * P.y * Q.x * Q.y
  let f := a ^ 2 - e
  let g := a ^ 2 + e
  ⟨a * f * (P.x * Q.y + P.y * Q.x), a * g * (P.y * Q.y - P.x * Q.x), f * g⟩

def edDouble (P : Coordinates) : Coordinates :=
  let b := (P.x + P.y) ^ 2
  let c := P.x ^ 2
  let d := P.y ^ 2
  let e := c + d
  let j := e - P.z ^ 2 * 2
  ⟨(b - e) * j, e * (c - d), e * j⟩

def edNeg (P : Coordinates) : Coordinates := ⟨-P.x, P.y, P.z⟩
def edMul : Nat → Coordinates → Coordinates
  | 0, _ => identity
  | n + 1, P => edAdd (edMul n P) P

private theorem edMul_eq (n : Nat) (P : Coordinates) : mulCoordinates n P = edMul n P := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (fun R => edAdd R P) ih

private theorem point_eq (P : EdwardsPoint) : coordinates (toModelPoint P) = point P := by
  simpa only [field_sum] using! point_coordinates P

def edMultiScalarSum (scalars : Slice Scalar) (points : Slice EdwardsPoint) : Nat → Coordinates
  | 0 => identity
  | n+1 => edAdd (edMultiScalarSum scalars points n)
      (edMul (scalarVal scalars.val[n]!) (point points.val[n]!))

private theorem edMultiScalarSum_eq (scalars : Slice Scalar) (points : Slice EdwardsPoint) (n : Nat) :
    sumCoordinates scalars points n = edMultiScalarSum scalars points n := by
  induction n with
  | zero => exact identity_coordinates
  | succ n ih =>
    simp only [sumCoordinates, edMultiScalarSum, ih, edMul_eq, point_eq, scalar_sum]
    rfl

def samePoint (P Q : Coordinates) : Prop := P.x * Q.z = Q.x * P.z ∧ P.y * Q.z = Q.y * P.z
def sameClass (P Q : Coordinates) : Prop := P.x * Q.y = P.y * Q.x

def sliceBytes {n : Usize} (len : Usize) (bs : Array U8 n) (start : Nat) : Array U8 len :=
  Array.make len (List.ofFn fun i : Fin len.val => bs[start + i.val]!) (by simp)

def canonicalEdwards (bs : Array U8 57#usize) : Prop :=
  let y := leBytes (sliceBytes 56#usize bs 0)
  y < p ∧ bs[56]!.val % 128 = 0 ∧
    ∃ x < p, (x ^ 2 + y ^ 2 + 39081 * x ^ 2 * y ^ 2) % p = 1 ∧ (x = 0 → bs[56]!.val = 0)

private theorem canonical_iff (bs : Array U8 57#usize) :
    EdwardsProofs.CanonicalEdwardsEncoding bs ↔ canonicalEdwards bs := by
  simpa only [bytes_sum] using! canonical_edwards bs

local macro "ed_spec" t:term : tactic =>
  `(tactic| simpa only [on_curve_iff, valid_decaf, valid_scalar, point_eq, base_coordinates,
    identity_coordinates, scalar_sum, same_edwards, same_decaf, edMul_eq, edMultiScalarSum_eq] using! $t)

theorem edwards_add (P Q : EdwardsPoint) (hp : onEdwardsCurve P) (hq : onEdwardsCurve Q) :
    ∃ R, EdwardsPoint.add P Q = ok R ∧ onEdwardsCurve R ∧ point R = edAdd (point P) (point Q) := by
  ed_spec (edwards_add_coords P Q ((on_curve_iff P).mpr hp) ((on_curve_iff Q).mpr hq))
theorem edwards_double (P : EdwardsPoint) (hp : onEdwardsCurve P) :
    ∃ R, EdwardsPoint.double P = ok R ∧ onEdwardsCurve R ∧ point R = edDouble (point P) := by
  ed_spec (edwards_double_coords P ((on_curve_iff P).mpr hp))
theorem edwards_sub (P Q : EdwardsPoint) (hp : onEdwardsCurve P) (hq : onEdwardsCurve Q) :
    ∃ R, EdwardsPoint.sub P Q = ok R ∧ onEdwardsCurve R ∧ point R = edAdd (point P) (edNeg (point Q)) := by
  ed_spec (edwards_sub_coords P Q ((on_curve_iff P).mpr hp) ((on_curve_iff Q).mpr hq))
theorem edwards_neg (P : EdwardsPoint) (hp : onEdwardsCurve P) :
    ∃ R, EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧ onEdwardsCurve R ∧ point R = edNeg (point P) := by
  ed_spec (edwards_neg_coords P ((on_curve_iff P).mpr hp))

theorem edwards_mul_scalar (P : EdwardsPoint) (s : Scalar) (hp : onEdwardsCurve P) (hs : validScalar s) :
    ∃ R, EdwardsPoint.mul_scalar P s = ok R ∧ onEdwardsCurve R ∧ samePoint (point R) (edMul (scalarVal s) (point P)) := by
  ed_spec (edwards_mul_coords P s ((on_curve_iff P).mpr hp) ((valid_scalar s).mpr hs))
theorem edwards_mul_base (s : Scalar) (hs : validScalar s) :
    ∃ R, EdwardsPoint.mul_base s = ok R ∧ onEdwardsCurve R ∧
      samePoint (point R) (edMul (scalarVal s) basepoint) := by
  ed_spec (edwards_mul_base_coords s ((valid_scalar s).mpr hs))

theorem edwards_vartime_double_scalar_mul_basepoint (a : Scalar) (P : EdwardsPoint) (b : Scalar)
    (hp : onEdwardsCurve P) (ha : validScalar a) (hb : validScalar b) :
    ∃ R, EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ onEdwardsCurve R ∧
      samePoint (point R) (edAdd (edMul (scalarVal a) (point P)) (edMul (scalarVal b) basepoint)) := by
  ed_spec (edwards_double_scalar_coords a P b ((on_curve_iff P).mpr hp)
    ((valid_scalar a).mpr ha) ((valid_scalar b).mpr hb))

theorem edwards_vartime_multiscalar_mul (scalars : Slice Scalar) (points : Slice EdwardsPoint)
    (hs : ∀ i < scalars.val.length, validScalar scalars.val[i]!)
    (hp : ∀ i < points.val.length, onEdwardsCurve points.val[i]!) :
    (EdwardsPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, EdwardsPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧ onEdwardsCurve R ∧
        samePoint (point R) (edMultiScalarSum scalars points scalars.val.length)) := by
  ed_spec (edwards_multiscalar_coords scalars points
    (fun i hi => (valid_scalar _).mpr (hs i hi)) (fun i hi => (on_curve_iff _).mpr (hp i hi)))

theorem edwards_basepoint_order_q :
    ∃ B, EdwardsPoint.BASEPOINT = ok B ∧ onEdwardsCurve B ∧ point B = basepoint ∧
      samePoint (edMul q basepoint) identity ∧ ∀ m, 0 < m → m < q → ¬ samePoint (edMul m basepoint) identity := by
  ed_spec edwards_basepoint_coords
theorem edwards_is_torsion_free (P : EdwardsPoint) (hp : onEdwardsCurve P) :
    ∃ c, EdwardsPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ samePoint (edMul q (point P)) identity) ∧ (c = 0#u8 ∨ c = 1#u8) := by
  ed_spec (edwards_torsion_coords P ((on_curve_iff P).mpr hp))

theorem edwards_decompress_and_roundtrip (bs : Array U8 57#usize) :
    ∃ opt, edwards.CompressedEdwardsY.decompress bs = ok opt ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (opt.flag = 1#u8 ↔ canonicalEdwards bs) ∧
      (opt.flag = 1#u8 → onEdwardsCurve opt.value ∧ EdwardsPoint.compress opt.value = ok bs) := by
  obtain ⟨opt, e, bit, _, hc, hr⟩ := EdwardsProofs.rust_edwards_decompress_spec bs
  exact ⟨opt, e, bit, hc.trans (canonical_iff bs), fun h => ⟨(on_curve_iff _).mp (hr h).1, (hr h).2⟩⟩

/-! ## Decaf448 (RFC 9496)

`sameClass` is the residue-field form of the determinant test `decafEq`.
-/

open decaf (DecafPoint CompressedDecaf)
def decafGeneratorBytes : Bytes56 :=
  Array.from (List.ofFn fun i : Fin 56 => if i.val < 28 then 0x66#u8 else 0x33#u8) (by simp)

theorem decaf_generator_prime_order_q :
    validDecaf DecafPoint.GENERATOR ∧ point DecafPoint.GENERATOR = edDouble basepoint ∧
      sameClass (edMul q (point DecafPoint.GENERATOR)) identity ∧
      (∀ m, 0 < m → m < q → ¬ sameClass (edMul m (point DecafPoint.GENERATOR)) identity) ∧
      DecafPoint.compress DecafPoint.GENERATOR = ok decafGeneratorBytes := by
  ed_spec decaf_generator_coords

theorem decaf_add (P Q : DecafPoint) (hp : validDecaf P) (hq : validDecaf Q) :
    ∃ R, DecafPoint.add P Q = ok R ∧ validDecaf R ∧ point R = edAdd (point P) (point Q) := by
  ed_spec (decaf_add_coords P Q ((valid_decaf P).mpr hp) ((valid_decaf Q).mpr hq))
theorem decaf_sub (P Q : DecafPoint) (hp : validDecaf P) (hq : validDecaf Q) :
    ∃ R, DecafPoint.sub P Q = ok R ∧ validDecaf R ∧ point R = edAdd (point P) (edNeg (point Q)) := by
  ed_spec (decaf_sub_coords P Q ((valid_decaf P).mpr hp) ((valid_decaf Q).mpr hq))
theorem decaf_double (P : DecafPoint) (hp : validDecaf P) :
    ∃ R, DecafPoint.double P = ok R ∧ validDecaf R ∧ point R = edDouble (point P) := by
  ed_spec (decaf_double_coords P ((valid_decaf P).mpr hp))
theorem decaf_neg (P : DecafPoint) (hp : validDecaf P) :
    ∃ R, DecafPoint.neg P = ok R ∧ validDecaf R ∧ point R = edNeg (point P) := by
  ed_spec (decaf_neg_coords P ((valid_decaf P).mpr hp))

theorem decaf_mul_scalar (P : DecafPoint) (s : Scalar) (hp : validDecaf P) (hs : validScalar s) :
    ∃ R, DecafPoint.mul_scalar P s = ok R ∧ validDecaf R ∧ samePoint (point R) (edMul (scalarVal s) (point P)) := by
  ed_spec (decaf_mul_coords P s ((valid_decaf P).mpr hp) ((valid_scalar s).mpr hs))

theorem decaf_mul_base (s : Scalar) (hs : validScalar s) :
    ∃ R, DecafPoint.mul_base s = ok R ∧ validDecaf R ∧
      samePoint (point R) (edMul (scalarVal s) (edDouble basepoint)) := by
  ed_spec (decaf_mul_base_coords s ((valid_scalar s).mpr hs))

theorem decaf_vartime_double_scalar_mul_basepoint (a : Scalar) (P : DecafPoint) (b : Scalar)
    (hp : validDecaf P) (ha : validScalar a) (hb : validScalar b) :
    ∃ R, DecafPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ validDecaf R ∧
      samePoint (point R)
        (edAdd (edMul (scalarVal a) (point P)) (edMul (scalarVal b) (edDouble basepoint))) := by
  ed_spec (decaf_double_scalar_coords a P b ((valid_decaf P).mpr hp)
    ((valid_scalar a).mpr ha) ((valid_scalar b).mpr hb))

theorem decaf_vartime_multiscalar_mul (scalars : Slice Scalar) (points : Slice DecafPoint)
    (hs : ∀ i < scalars.val.length, validScalar scalars.val[i]!)
    (hp : ∀ i < points.val.length, validDecaf points.val[i]!) :
    (DecafPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, DecafPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧ validDecaf R ∧
        samePoint (point R) (edMultiScalarSum scalars points scalars.val.length)) := by
  ed_spec (decaf_multiscalar_coords scalars points
    (fun i hi => (valid_scalar _).mpr (hs i hi)) (fun i hi => (valid_decaf _).mpr (hp i hi)))

open Classical in
theorem decaf_ct_eq (P Q : DecafPoint) (hp : validDecaf P) (hq : validDecaf Q) :
    DecafPoint.Insts.SubtleConstantTimeEq.ct_eq P Q = ok (if decafEq P Q then 1#u8 else 0#u8) := by
  simpa only [decaf_eq_iff] using! DecafProofs.rust_decaf_ct_eq_spec P Q ((valid_decaf P).mpr hp) ((valid_decaf Q).mpr hq)
theorem decaf_compress_quotient_invariant (P Q : DecafPoint) (hp : validDecaf P) (hq : validDecaf Q)
    (he : decafEq P Q) : ∃ bs, DecafPoint.compress P = ok bs ∧ DecafPoint.compress Q = ok bs := by
  obtain ⟨bs, e, _, h⟩ := DecafProofs.rust_decaf_compress_spec P ((valid_decaf P).mpr hp)
  exact ⟨bs, e, (h Q ((valid_decaf Q).mpr hq) ((decaf_eq_iff P Q).mpr he)).symm.trans e⟩

theorem decaf_decompress_and_roundtrip (bs : Bytes56) :
    ∃ opt, CompressedDecaf.decompress bs = ok opt ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (opt.flag = 1#u8 → leBytes bs < p ∧ leBytes bs % 2 = 0 ∧ validDecaf opt.value ∧
        DecafPoint.compress opt.value = ok bs) ∧
      (opt.flag = 0#u8 → DecafPoint.IDENTITY = ok opt.value ∧ validDecaf opt.value) := by
  simpa only [valid_decaf, field_bytes, bytes_sum] using! decaf_decompress bs
theorem decaf_compress_decompress_roundtrip (P : DecafPoint) (hp : validDecaf P) :
    ∃ bs opt, DecafPoint.compress P = ok bs ∧ CompressedDecaf.decompress bs = ok opt ∧
      opt.flag = 1#u8 ∧ decafEq opt.value P := by
  simpa only [decaf_eq_iff] using! DecafProofs.rust_decaf_compress_decompress_roundtrip P ((valid_decaf P).mpr hp)
theorem decaf_from_uniform_bytes (bs : Array U8 112#usize) :
    ∃ P, DecafPoint.from_uniform_bytes bs = ok P ∧ validDecaf P ∧
      EdwardsProofs.toModelPoint P =
        Curve448Math.Decaf.fromUniformBytes (Vector.ofFn fun i => ⟨bs[i.val]!.bv⟩) := by
  obtain ⟨P, e, hp, hm⟩ := DecafProofs.rust_decaf_from_uniform_bytes_spec bs
  exact ⟨P, e, (valid_decaf _).mp hp, hm⟩

/-! ## SHAKE256 (FIPS 202) -/

open Shake256Proofs (toByte)

/-- Any initial output buffer is overwritten and the sponge is cleared to zero. -/
theorem shake256_finalize_into (N : Usize) (state : shake256.Shake256) (output : Array U8 N)
    (message : List U8) (h : Shake256Proofs.ValidSponge state message) :
    ∃ out, shake256.Shake256.finalize_into state output = ok (Shake256Proofs.empty, out) ∧
      out.val.map toByte = Curve448Math.Shake256.shake256 (message.map toByte) N.val :=
  shake256_result_bytes _ message (Shake256Proofs.finalize_into_spec N state output message h)

theorem shake256_one_shot (N : Usize) (message : Slice U8) (output : Array U8 N) :
    ∃ out, (do let state ← shake256.Shake256.new
               let state ← shake256.Shake256.update state message
               shake256.Shake256.finalize_into state output) = ok (Shake256Proofs.empty, out) ∧
      out.val.map toByte = Curve448Math.Shake256.shake256 (message.val.map toByte) N.val :=
  shake256_result_bytes _ message.val (Shake256Proofs.one_shot N message output)

theorem shake256_streaming_equivalence (N : Usize) (chunks : List (Slice U8)) (output : Array U8 N) :
    ∃ out, (do let state ← shake256.Shake256.new
               let state ← Shake256Proofs.updateChunks state chunks
               shake256.Shake256.finalize_into state output) = ok (Shake256Proofs.empty, out) ∧
      out.val.map toByte =
        Curve448Math.Shake256.shake256 ((chunks.flatMap Slice.val).map toByte) N.val :=
  shake256_result_bytes _ (chunks.flatMap Slice.val) (Shake256Proofs.streaming_equivalence N chunks output)

theorem shake256_zeroize (state : shake256.Shake256) :
    let cleared : shake256.Shake256 :=
      ⟨Array.repeat 25#usize 0#u64, Array.repeat 136#usize 0#u8, 0#usize⟩
    shake256.Shake256.Insts.ZeroizeZeroize.zeroize state = ok cleared ∧
      shake256.Shake256.Insts.CoreOpsDropDrop.drop state = ok cleared :=
  ⟨Shake256Proofs.zeroize_spec state, Shake256Proofs.drop_spec state⟩

/-! ## Ed448 (RFC 8032)

Key derivation, nonce generation, prehashing and verification use the
FIPS 202 SHAKE256 model. The strict mode checks subgroup membership and uses
the cofactorless equation.
-/

theorem ed448_signing_key_bytes (seed : Array U8 57#usize) :
    ed448.SigningKey.from_bytes seed = ok seed ∧ ed448.SigningKey.to_bytes seed = ok seed :=
  ⟨Ed448Proofs.rust_ed448_signing_key_from_bytes seed,
    Ed448Proofs.rust_ed448_signing_key_to_bytes seed⟩

theorem ed448_verifying_key_to_bytes (vk : ed448.VerifyingKey) :
    ed448.VerifyingKey.to_bytes vk = ok vk.bytes :=
  Ed448Proofs.rust_ed448_verifying_key_to_bytes vk

theorem ed448_signature_bytes (bytes : Array U8 114#usize) :
    ed448.Signature.from_bytes bytes = ok bytes ∧ ed448.Signature.to_bytes bytes = ok bytes :=
  ⟨Ed448Proofs.rust_ed448_signature_from_bytes bytes, Ed448Proofs.rust_ed448_signature_to_bytes bytes⟩

theorem ed448_is_strict_key (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point) :
    ∃ result, ed448.VerifyingKey.is_strict_key vk = ok result ∧
      (result = true ↔ ¬ samePoint (point vk.point) identity ∧
        samePoint (edMul q (point vk.point)) identity) := by
  have onCurve := (on_curve_iff _).mpr hv
  simpa only [same_edwards, point_eq, identity_coordinates, mul_coordinates _ onCurve.2, edMul_eq] using!
    Ed448Proofs.rust_ed448_is_strict_key_spec vk onCurve

theorem ed448_verifying_key_from_bytes (bs : Array U8 57#usize) :
    ∃ res, ed448.VerifyingKey.from_bytes bs = ok res ∧
      ((∃ vk, res = .Ok vk) ↔ canonicalEdwards bs) ∧ (res = .Err .InvalidPublicKey ↔ ¬ canonicalEdwards bs) ∧
      ∀ vk, res = .Ok vk → onEdwardsCurve vk.point ∧ vk.bytes = bs ∧ EdwardsPoint.compress vk.point = ok bs := by
  simpa only [on_curve_iff, canonical_iff] using! Ed448Proofs.rust_ed448_verifying_key_from_bytes_spec bs

/-- A Rust verifying key carries the on-curve invariant established by its constructors. -/
theorem ed448_strict_key_prime_order (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (h : ed448.VerifyingKey.is_strict_key vk = ok true) :
    samePoint (edMul q (point vk.point)) identity ∧
      ∀ m, 0 < m → m < q → ¬ samePoint (edMul m (point vk.point)) identity := by
  ed_spec (strict_key_coords vk ((on_curve_iff _).mpr hv) h)

theorem ed448_expand_seed_hash (hash : Array U8 114#usize) :
    ∃ s pre pruned, ed448.expand_seed_hash hash = ok ((s, pre), pruned) ∧
      pruned[0]! = (hash[0]! &&& 0xfc#u8) ∧ pruned[55]! = (hash[55]! ||| 0x80#u8) ∧ pruned[56]! = 0#u8 ∧
      (∀ i < 114, i ≠ 0 → i ≠ 55 → i ≠ 56 → pruned[i]! = hash[i]!) ∧ validScalar s.value ∧
      scalarVal s.value = leBytes (sliceBytes 56#usize pruned 0) % q ∧ pre.value = sliceBytes 57#usize hash 57 := by
  scalar_spec (Ed448Proofs.rust_ed448_expand_seed_hash_spec hash)
theorem ed448_decode_signature (sig : ed448.Signature) :
    let r := sliceBytes 57#usize sig 0
    let s := leBytes (sliceBytes 56#usize sig 57)
    ∃ res, ed448.decode_signature sig = ok res ∧
      ((∃ R S, res = .Ok (r, R, S)) ↔ canonicalEdwards r ∧ sig[113]! = 0#u8 ∧ s < q) ∧
      (res = .Err .InvalidSignature ↔ ¬ (canonicalEdwards r ∧ sig[113]! = 0#u8 ∧ s < q)) ∧
      ∀ enc R S, res = .Ok (enc, R, S) → enc = r ∧ onEdwardsCurve R ∧
        EdwardsPoint.compress R = ok enc ∧ validScalar S ∧ scalarVal S = s := by
  simpa only [on_curve_iff, canonical_iff, valid_scalar, bytes_sum, scalar_sum] using!
    Ed448Proofs.rust_ed448_decode_signature_spec sig
theorem ed448_verify_equation (A R : EdwardsPoint) (s k : Scalar) (hA : onEdwardsCurve A)
    (hR : onEdwardsCurve R) (hs : validScalar s) (hk : validScalar k) (strict : Bool) :
    let lhs := edMul (scalarVal s) basepoint
    let rhs := edAdd (point R) (edMul (scalarVal k) (point A))
    ∃ res, ed448.verify_equation A R s k strict = ok res ∧
      (res = .Ok () ↔ if strict then samePoint lhs rhs else
        samePoint (edDouble (edDouble (edAdd lhs (edNeg rhs)))) identity) := by
  ed_spec (verify_equation A R s k ((on_curve_iff A).mpr hA) ((on_curve_iff R).mpr hR)
    ((valid_scalar s).mpr hs) ((valid_scalar k).mpr hk) strict)

theorem ed448_sign_verify_algebraic_completeness (secret r k : Scalar)
    (hsecret : validScalar secret) (hr : validScalar r) (hk : validScalar k) :
    ∃ vk R enc sig R' s, ed448.public_key_from_scalar secret = ok vk ∧ EdwardsPoint.mul_base r = ok R ∧
      EdwardsPoint.compress R = ok enc ∧ ed448.assemble_signature enc r k secret = ok sig ∧
      ed448.decode_signature sig = ok (.Ok (enc, R', s)) ∧ scalarVal s = (scalarVal r + scalarVal k * scalarVal secret) % q ∧
      (∀ strict, ed448.verify_equation vk.point R' s k strict = ok (.Ok ())) ∧
      (scalarVal secret ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) := by
  scalar_spec (sign_verify_both secret r k ((valid_scalar _).mpr hsecret) ((valid_scalar _).mpr hr) ((valid_scalar _).mpr hk))

private def ed448Shake (msg : List U8) (n : Nat) : List U8 :=
  (Curve448Math.Shake256.shake256 (msg.map toByte) n).map Shake256Proofs.fromByte

private def leByteList (bs : List U8) (n : Nat) : Nat :=
  ∑ i ∈ Finset.range n, bs[i]!.val * 256 ^ i

private def ed448Hash (msg : List U8) : Nat := leByteList (ed448Shake msg 114) 114

/-- The RFC 8032 secret integer after SHAKE256 expansion and pruning. -/
def ed448PrunedSeed (seed : Array U8 57#usize) : Nat :=
  let hash := ed448Shake seed.val 114
  let pruned := ((hash.set 0 (hash[0]! &&& 0xfc#u8)).set 55 (hash[55]! ||| 0x80#u8)).set 56 0#u8
  leByteList pruned 57

/-- RFC 8032 domain separation, including the one-byte context length. -/
def ed448Dom4 (flag : U8) (context : List U8) : List U8 :=
  [83#u8, 105#u8, 103#u8, 69#u8, 100#u8, 52#u8, 52#u8, 56#u8] ++
    [flag, Shake256Proofs.fromByte (UInt8.ofNat context.length)] ++ context

/-- RFC 8032 signature bytes produced from the seed and SHAKE256 transcripts. -/
def ed448SigningOutput (seed : Array U8 57#usize) (vk : ed448.VerifyingKey)
    (sig : ed448.Signature) (dom msg : List U8) : Prop :=
  let r := ed448Hash (dom ++ (ed448Shake seed.val 114).drop 57 ++ msg)
  let enc := sliceBytes 57#usize sig 0
  let k := ed448Hash (dom ++ enc.val ++ vk.bytes.val ++ msg)
  (∃ R, Curve448Math.Edwards.OnCurve R ∧ coordinates R = edMul r basepoint ∧
    EdwardsProofs.toModelBytes enc = Curve448Math.Edwards.compress R) ∧
    leBytes (sliceBytes 56#usize sig 57) = (r + k * ed448PrunedSeed seed) % q ∧
    sig[113]! = 0#u8

/-- Strict verification requires a nonidentity key killed by the subgroup order. -/
def StrictKey (vk : ed448.VerifyingKey) : Prop :=
  ¬ samePoint (point vk.point) identity ∧ samePoint (edMul q (point vk.point)) identity

/-- Canonical signature decoding and the RFC challenge and verification equation. -/
def ed448Equation (vk : ed448.VerifyingKey) (sig : ed448.Signature)
    (dom msg : List U8) (strict : Bool) : Prop :=
  let enc := sliceBytes 57#usize sig 0
  let s := leBytes (sliceBytes 56#usize sig 57)
  let k := ed448Hash (dom ++ enc.val ++ vk.bytes.val ++ msg) % q
  sig[113]! = 0#u8 ∧ s < q ∧
    ∃ R, Curve448Math.Edwards.decompress (EdwardsProofs.toModelBytes enc) = some R ∧
      let lhs := edMul s basepoint
      let rhs := edAdd (coordinates R) (edMul k (point vk.point))
      if strict then samePoint lhs rhs
      else samePoint (edDouble (edDouble (edAdd lhs (edNeg rhs)))) identity

private theorem ed448_digits_list (ls : List U8) (n : Nat) :
    ScalarCompleteProofs.digits 256 (fun i => ls[i]!.val) n = leByteList ls n := by
  induction n with
  | zero => simp [ScalarCompleteProofs.digits, leByteList]
  | succ n ih =>
    simp only [leByteList, ScalarCompleteProofs.digits, Finset.sum_range_succ, ih,
      Nat.mul_comm (256 ^ n)]

private theorem ed448_pruned_seed_eq (seed : Array U8 57#usize) :
    Ed448Proofs.prunedSeed seed = ed448PrunedSeed seed :=
  ed448_digits_list _ _

private theorem ed448_hash_eq (msg : List U8) : Ed448Proofs.hashInteger msg = ed448Hash msg :=
  ed448_digits_list _ _

private theorem ed448_dom4_eq (flag : U8) (context : List U8) :
    Ed448Proofs.dom4Bytes flag context = ed448Dom4 flag context := rfl

private theorem ed448_shake_eq (msg : List U8) (n : Nat) :
    Ed448Proofs.shakeBytes msg n = ed448Shake msg n := rfl

private theorem ed448_slice_eq {n : Usize} (len : Usize) (bs : Array U8 n) (start : Nat) :
    Ed448Proofs.byteSlice len bs start = sliceBytes len bs start := rfl

private theorem ed448_order_eq : Curve448Math.q = q := Curve448Math.q_eq_rfc

private theorem ed448_base_coords (n : Nat) :
    coordinates (Curve448Math.Edwards.scalarAction n Curve448Math.Edwards.basepoint) =
      edMul n basepoint := by
  rw [mul_coordinates n Curve448Math.Edwards.basepoint_onCurve, base_coordinates, edMul_eq]
  rfl

private theorem ed448_key_coords (A : EdwardsPoint) (hA : onEdwardsCurve A) (n : Nat) :
    coordinates (Curve448Math.Edwards.scalarAction n (toModelPoint A)) = edMul n (point A) := by
  rw [mul_coordinates n ((on_curve_iff A).mpr hA).2, point_eq, edMul_eq]

private theorem ed448_strict_key_iff (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point) :
    Ed448Proofs.StrictKey vk ↔ StrictKey vk := by
  simp only [Ed448Proofs.StrictKey, StrictKey, same_edwards, ed448_key_coords vk.point hv,
    ed448_order_eq, point_eq, identity_coordinates]
  rfl

private theorem ed448_signing_output_iff (seed : Array U8 57#usize) (vk : ed448.VerifyingKey)
    (sig : ed448.Signature) (dom msg : List U8) :
    Ed448Proofs.SigningOutput seed vk sig dom msg ↔ ed448SigningOutput seed vk sig dom msg := by
  let r := ed448Hash (dom ++ (ed448Shake seed.val 114).drop 57 ++ msg)
  let P := Curve448Math.Edwards.scalarAction r Curve448Math.Edwards.basepoint
  have hp := Curve448Math.Edwards.scalarAction_onCurve r Curve448Math.Edwards.basepoint_onCurve
  have pointEq : coordinates P = edMul r basepoint := ed448_base_coords r
  simp only [Ed448Proofs.SigningOutput, ed448SigningOutput, ed448_pruned_seed_eq, ed448_hash_eq, bytes_sum,
    ed448_shake_eq, ed448_slice_eq, ed448_order_eq]
  constructor
  · rintro ⟨enc, scalar, finalByte⟩
    exact ⟨⟨P, hp, pointEq, enc⟩, scalar, finalByte⟩
  · rintro ⟨⟨R, hR, eR, enc⟩, scalar, finalByte⟩
    exact ⟨enc.trans (compress_coordinates_congr hR hp (eR.trans pointEq.symm)), scalar, finalByte⟩

open Curve448Math in
private theorem ed448_relation_coords (A : EdwardsPoint) (hA : onEdwardsCurve A)
    (R : Edwards.Coords) (hR : Edwards.OnCurve R) (s k : Nat) (strict : Bool) :
    let S := Edwards.scalarAction s Edwards.basepoint
    let T := Edwards.add R (Edwards.scalarAction k (toModelPoint A))
    let lhs := edMul s basepoint
    let rhs := edAdd (coordinates R) (edMul k (point A))
    (if strict then Edwards.ProjEq S T else
      Edwards.ProjEq (Edwards.double (Edwards.double (Edwards.add S (Edwards.neg T))))
        Edwards.identity) ↔
    (if strict then samePoint lhs rhs else
      samePoint (edDouble (edDouble (edAdd lhs (edNeg rhs)))) identity) := by
  dsimp only
  let S := Edwards.scalarAction s Edwards.basepoint
  let K := Edwards.scalarAction k (toModelPoint A)
  let T := Edwards.add R K
  let D := Edwards.add S (Edwards.neg T)
  have hS := Edwards.scalarAction_onCurve s Edwards.basepoint_onCurve
  have hK := Edwards.scalarAction_onCurve k ((on_curve_iff A).mpr hA).2
  have hT := Edwards.add_complete hR hK
  have hD := Edwards.add_complete hS (Edwards.neg_onCurve hT)
  have sCoord : coordinates S = edMul s basepoint := ed448_base_coords s
  have kCoord : coordinates K = edMul k (point A) := ed448_key_coords A hA k
  have tCoord : coordinates T = edAdd (coordinates R) (edMul k (point A)) := by
    change coordinates (Edwards.add R K) = _
    rw [add_coordinates hR hK, kCoord]
    rfl
  have dCoord : coordinates D =
      edAdd (edMul s basepoint) (edNeg (edAdd (coordinates R) (edMul k (point A)))) := by
    change coordinates (Edwards.add S (Edwards.neg T)) = _
    rw [add_coordinates hS (Edwards.neg_onCurve hT), sCoord, neg_coordinates hT, tCoord]
    rfl
  cases strict
  · change Edwards.ProjEq (Edwards.double (Edwards.double D)) Edwards.identity ↔ _
    rw [same_edwards, double_coordinates (Edwards.double_complete hD),
      double_coordinates hD, dCoord, identity_coordinates]
    rfl
  · change Edwards.ProjEq S T ↔ _
    rw [same_edwards, sCoord, tCoord]
    rfl

private theorem ed448_equation_iff (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (sig : ed448.Signature) (dom msg : List U8) (strict : Bool) :
    Ed448Proofs.SignatureEquation vk sig dom msg strict ↔ ed448Equation vk sig dom msg strict := by
  simp only [Ed448Proofs.SignatureEquation, ed448Equation, ed448_hash_eq,
    bytes_sum, ed448_slice_eq, ed448_order_eq]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply exists_congr
  intro R
  apply and_congr_right
  intro decoded
  exact ed448_relation_coords vk.point hv R
    (Curve448Math.Edwards.decompress_onCurve decoded) _ _ strict

theorem ed448_signing_key_verifying_key (seed : Array U8 57#usize) :
    ∃ sk vk, ed448.SigningKey.from_bytes seed = ok sk ∧
      ed448.SigningKey.verifying_key sk = ok vk ∧
      onEdwardsCurve vk.point ∧ samePoint (point vk.point) (edMul (ed448PrunedSeed seed) basepoint) ∧
      EdwardsProofs.toModelBytes vk.bytes =
        Curve448Math.Edwards.compress
          (Curve448Math.Edwards.scalarAction (ed448PrunedSeed seed) Curve448Math.Edwards.basepoint) ∧
      (ed448.VerifyingKey.is_strict_key vk = ok true ↔ ed448PrunedSeed seed % q ≠ 0) := by
  rw [← ed448_pruned_seed_eq seed]
  obtain ⟨vk, ev, hv, eq, bytes, strict⟩ := ed448_key_derivation seed
  refine ⟨seed, vk, rfl, ev, (on_curve_iff _).mp hv, ?_, bytes, strict⟩
  ed_spec eq

theorem ed448_verify_soundness (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (msg : Slice U8) (sig : ed448.Signature) :
    ∃ res, ed448.VerifyingKey.verify vk msg sig = ok res ∧
      (res = .Ok () ↔ ed448Equation vk sig (ed448Dom4 0#u8 []) msg.val false) :=
  by
    simpa only [ed448_dom4_eq, ← ed448_equation_iff vk hv] using
      Ed448Proofs.rust_ed448_verify_spec vk ((on_curve_iff _).mpr hv) msg sig

theorem ed448_verify_with_context_soundness (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (msg ctx : Slice U8) (sig : ed448.Signature) :
    if ctx.val.length > 255 then
      ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Err .ContextTooLong)
    else ∃ res, ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok res ∧
      (res = .Ok () ↔ ed448Equation vk sig (ed448Dom4 0#u8 ctx.val) msg.val false) :=
  by
    simpa only [ed448_dom4_eq, ← ed448_equation_iff vk hv] using
      Ed448Proofs.rust_ed448_verify_with_context_spec vk ((on_curve_iff _).mpr hv) msg ctx sig

theorem ed448_verify_prehashed_soundness (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (msg ctx : Slice U8) (sig : ed448.Signature) :
    if ctx.val.length > 255 then
      ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Err .ContextTooLong)
    else ∃ res, ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok res ∧
      (res = .Ok () ↔ ed448Equation vk sig (ed448Dom4 1#u8 ctx.val)
        (ed448Shake msg.val 64) false) :=
  by
    simpa only [ed448_dom4_eq, ed448_shake_eq, ← ed448_equation_iff vk hv] using
      Ed448Proofs.rust_ed448_verify_prehashed_spec vk ((on_curve_iff _).mpr hv) msg ctx sig

theorem ed448_verify_strict_soundness (vk : ed448.VerifyingKey) (hv : onEdwardsCurve vk.point)
    (msg : Slice U8) (sig : ed448.Signature) :
    ∃ res, ed448.VerifyingKey.verify_strict vk msg sig = ok res ∧
      (res = .Ok () ↔ StrictKey vk ∧
        ed448Equation vk sig (ed448Dom4 0#u8 []) msg.val true) :=
  by
    simpa only [ed448_dom4_eq, ← ed448_equation_iff vk hv, ← ed448_strict_key_iff vk hv] using
      Ed448Proofs.rust_ed448_verify_strict_spec vk ((on_curve_iff _).mpr hv) msg sig

theorem ed448_sign_verify_completeness (seed : Array U8 57#usize) (msg : Slice U8) :
    ∃ sk vk sig, ed448.SigningKey.from_bytes seed = ok sk ∧
      ed448.SigningKey.verifying_key sk = ok vk ∧ ed448.SigningKey.sign sk msg = ok sig ∧
      ed448.VerifyingKey.verify vk msg sig = ok (.Ok ()) ∧
      (ed448PrunedSeed seed % q ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true ∧
        ed448.VerifyingKey.verify_strict vk msg sig = ok (.Ok ())) ∧
      ed448SigningOutput seed vk sig (ed448Dom4 0#u8 []) msg.val :=
  by
    simpa only [ed448_dom4_eq, ed448_order_eq, ← ed448_signing_output_iff,
      ← ed448_pruned_seed_eq] using
      Ed448Proofs.rust_ed448_sign_verify_completeness seed msg

theorem ed448_sign_with_context_verify_completeness (seed : Array U8 57#usize) (msg ctx : Slice U8) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧
      (if ctx.val.length > 255 then
        ed448.SigningKey.sign_with_context seed msg ctx = ok (.Err .ContextTooLong) ∧
        ∀ sig, ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Err .ContextTooLong)
      else ∃ sig, ed448.SigningKey.sign_with_context seed msg ctx = ok (.Ok sig) ∧
        ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Ok ()) ∧
        ed448SigningOutput seed vk sig (ed448Dom4 0#u8 ctx.val) msg.val) :=
  by
    simpa only [ed448_dom4_eq, ← ed448_signing_output_iff] using
      Ed448Proofs.rust_ed448_sign_with_context_verify_completeness seed msg ctx

theorem ed448_sign_prehashed_verify_prehashed_completeness (seed : Array U8 57#usize) (msg ctx : Slice U8) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧
      (if ctx.val.length > 255 then
        ed448.SigningKey.sign_prehashed seed msg ctx = ok (.Err .ContextTooLong) ∧
        ∀ sig, ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Err .ContextTooLong)
      else ∃ sig, ed448.SigningKey.sign_prehashed seed msg ctx = ok (.Ok sig) ∧
        ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Ok ()) ∧
        ed448SigningOutput seed vk sig (ed448Dom4 1#u8 ctx.val) (ed448Shake msg.val 64)) :=
  by
    simpa only [ed448_dom4_eq, ed448_shake_eq, ← ed448_signing_output_iff] using
      Ed448Proofs.rust_ed448_sign_prehashed_verify_prehashed_completeness seed msg ctx

end Curve448Core.SoundnessContract
