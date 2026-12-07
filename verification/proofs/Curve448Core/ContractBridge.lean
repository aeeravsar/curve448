import Curve448Core.DecafProofs
import Curve448Core.Ed448Proofs
import Curve448Core.MontgomeryProofs

open Aeneas Aeneas.Std Result curve448
open Curve448Math (p q)

namespace Curve448Core.ContractBridge

open FieldProofs EdwardsProofs
open Curve448Math
open scoped BigOperators
open ScalarProofs (decode digit prefix_lt rust_scalar_reduce_wide_spec schoolbook_spec wideToNatRust)
open ScalarCompleteProofs (byte decodeBytes_digits digits rust_scalar_conditional_select_raw_spec)
open Ed448Proofs (prime_order)
open Edwards (Coords scalarAction scalarAction_onCurve basepoint_period)
open PrimeP (F residue residue_eq res_add res_mul res_pow isNeg_false)

set_option Elab.async false
set_option maxHeartbeats 250000
set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

theorem field_sum (a : field.FieldElement) :
    FieldProofs.toNatRust a =
      ∑ i ∈ Finset.range 8, a[i]!.val * 2 ^ (56 * i) := by
  change a[0]!.val + B*(a[1]!.val + B*(a[2]!.val + B*(a[3]!.val +
    B*(a[4]!.val + B*(a[5]!.val + B*(a[6]!.val + B*a[7]!.val)))))) = _
  simp only [B, Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceMul, Nat.reducePow]
  omega

theorem scalar_sum (s : scalar.Scalar) :
    ScalarProofs.toNatRust s =
      ∑ i ∈ Finset.range 7, s[i]!.val * 2 ^ (64 * i) := by
  change decode (digit s) 7 = _
  simp only [decode, digit, Array.getElem!_Nat_eq, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.reduceMul, Nat.reducePow]
  omega

theorem bytes_sum {n : Usize} (bs : Array U8 n) :
    ScalarCompleteProofs.bytesToNat bs =
      ∑ i ∈ Finset.range n.val, bs[i]!.val * 256 ^ i := by
  unfold ScalarCompleteProofs.bytesToNat
  induction n.val with
  | zero => simp [digits]
  | succ k ih =>
    rw [digits, Finset.sum_range_succ, ih, Nat.mul_comm (256 ^ k)]
    simp only [byte, Array.getElem!_Nat_eq]

theorem field_valid (a : field.FieldElement) :
    FieldProofs.ValidRust a ↔ ∀ i < 8, a[i]!.val < 2 ^ 56 := Iff.rfl

private theorem le_digits (n : Nat) (f : Nat → Nat) : leDigits 256 n f = digits 256 f n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [leDigits_append 256 n 1 f, ih, digits]
    simp only [leDigits, Nat.add_zero, Nat.mul_zero]

theorem field_bytes (bs : Array U8 56#usize) :
    FieldProofs.bytesToNat bs = ScalarCompleteProofs.bytesToNat bs := by
  unfold FieldProofs.bytesToNat ScalarCompleteProofs.bytesToNat
  simp only [le_digits, Array.getElem!_Nat_eq]
  rfl

theorem residue_zero (n : Nat) : residue n = 0 ↔ n % p = 0 := residue_eq
theorem residue_one (n : Nat) : residue n = 1 ↔ n % p = 1 := residue_eq

theorem residue_neg_eq {n m : Nat} : residue n = -residue m ↔ (n + m) % p = 0 := by
  rw [← residue_zero, res_add]
  constructor <;> intro h <;> grobner

theorem residue_sub_eq {r a b : Nat} :
    residue r = residue a - residue b ↔ (r + b) % p = a % p := by
  rw [← residue_eq, res_add]
  constructor <;> intro h <;> grobner


theorem from_bytes_mod_p (bs : Array U8 56#usize) :
    ∃ r, field.FieldElement.from_bytes_mod_p bs = ok r ∧ FieldProofs.ValidRust r ∧
      FieldProofs.toNatRust r % p = ScalarCompleteProofs.bytesToNat bs % p := by
  obtain ⟨r, hr, hv, he⟩ := rust_from_bytes_mod_p_spec bs
  exact ⟨r, hr, hv, by rw [← field_bytes, he]⟩

theorem field_to_bytes (a : field.FieldElement) (ha : FieldProofs.ValidRust a) :
    ∃ bs, field.FieldElement.to_bytes a = ok bs ∧
      ScalarCompleteProofs.bytesToNat bs = FieldProofs.toNatRust a % p := by
  obtain ⟨bs, hb, he⟩ := rust_to_bytes_spec a ha
  exact ⟨bs, hb, by rw [← field_bytes, he, toField_val]⟩

theorem field_sqrt_ratio (u v : field.FieldElement)
    (hu : FieldProofs.ValidRust u) (hv : FieldProofs.ValidRust v) :
    ∃ flag r, field.FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ FieldProofs.ValidRust r ∧
      (flag = 0#u8 ∨ flag = 1#u8) ∧ (FieldProofs.toNatRust r % p) % 2 = 0 ∧
      (flag = 1#u8 → (FieldProofs.toNatRust v * FieldProofs.toNatRust r ^ 2) % p = FieldProofs.toNatRust u % p) ∧
      (flag = 1#u8 ↔ ∃ x : Nat, (FieldProofs.toNatRust v * x ^ 2) % p = FieldProofs.toNatRust u % p) ∧
      (flag = 0#u8 → FieldProofs.toNatRust v % p ≠ 0 →
        (FieldProofs.toNatRust v * FieldProofs.toNatRust r ^ 2 + FieldProofs.toNatRust u) % p = 0) ∧
      (FieldProofs.toNatRust u % p = 0 → flag = 1#u8 ∧ FieldProofs.toNatRust r % p = 0) ∧
      (FieldProofs.toNatRust v % p = 0 → FieldProofs.toNatRust u % p ≠ 0 →
        flag = 0#u8 ∧ FieldProofs.toNatRust r % p = 0) := by
  obtain ⟨c, r, he, hr, ex, sq, nsq, even, zeroU, zeroV⟩ :=
    FieldCompleteProofs.rust_sqrt_ratio_m1_sound u v hu hv
  obtain ⟨c', r', he', _, _, bits⟩ := FieldCompleteProofs.rust_sqrt_ratio_m1_spec u v hu hv
  have hc : c' = c := congrArg Prod.fst (Result.ok_injective (he'.symm.trans he))
  have hbits : c = 0#u8 ∨ c = 1#u8 := by rwa [hc] at bits
  refine ⟨c, r, he, hr, hbits, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← toField_val r]
    exact isNeg_false.mp even
  · simpa only [toField, ← res_pow, ← res_mul, residue_eq] using sq
  · rw [ex]
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x.val, residue_eq.mp (by
        rw [res_mul, res_pow, show residue x.val = x from Fin.ofNat_val_eq_self x]
        exact hx)⟩
    · rintro ⟨x, hx⟩
      refine ⟨residue x, ?_⟩
      have h := residue_eq.mpr hx
      rw [res_mul, res_pow] at h
      exact h
  · intro hflag hv0
    have hv' : toField v ≠ 0 := fun h => hv0 ((residue_zero _).mp h)
    apply residue_neg_eq.mp
    rw [res_mul, res_pow]
    exact nsq hflag hv'
  · intro h
    obtain ⟨flag, zero⟩ := zeroU ((residue_zero _).mpr h)
    exact ⟨flag, (residue_zero _).mp zero⟩
  · intro hzero hne
    obtain ⟨flag, zero⟩ := zeroV ((residue_zero _).mpr hzero) (fun h => hne ((residue_zero _).mp h))
    exact ⟨flag, (residue_zero _).mp zero⟩

theorem on_curve (P : edwards.EdwardsPoint) :
    OnCurveRust P ↔
      FieldProofs.ValidRust P.x ∧ FieldProofs.ValidRust P.y ∧ FieldProofs.ValidRust P.z ∧
      FieldProofs.toNatRust P.z % p ≠ 0 ∧
      ((FieldProofs.toNatRust P.x ^ 2 + FieldProofs.toNatRust P.y ^ 2) * FieldProofs.toNatRust P.z ^ 2 +
        39081 * FieldProofs.toNatRust P.x ^ 2 * FieldProofs.toNatRust P.y ^ 2) % p =
          FieldProofs.toNatRust P.z ^ 4 % p := by
  have curve :
      Edwards.OnCurve (toModelPoint P) ↔ FieldProofs.toNatRust P.z % p ≠ 0 ∧
        ((FieldProofs.toNatRust P.x ^ 2 + FieldProofs.toNatRust P.y ^ 2) * FieldProofs.toNatRust P.z ^ 2 +
          39081 * FieldProofs.toNatRust P.x ^ 2 * FieldProofs.toNatRust P.y ^ 2) % p =
            FieldProofs.toNatRust P.z ^ 4 % p := by
    have equation (x y z : F) :
        z^2 * (x^2 + y^2) = z^4 + PrimeP.d*x^2*y^2 ↔
          (x^2 + y^2)*z^2 + 39081*x^2*y^2 = z^4 := by
      unfold PrimeP.d
      constructor <;> intro h <;> grobner
    unfold Edwards.OnCurve Edwards.Curve toModelPoint
    dsimp only
    refine and_congr (not_congr (residue_zero _)) ?_
    rw [← residue_eq]
    simpa only [toField, res_add, res_mul, res_pow, show residue 39081 = (39081 : F) from rfl] using
      equation (toField P.x) (toField P.y) (toField P.z)
  simp only [OnCurveRust, ValidPointRust, curve, and_assoc]

private theorem field_representative (x : F) : ∃ a, ValidRust a ∧ toField a = x := by
  let v := toLEBytes 56 x.val
  let bs : Array U8 56#usize := Array.make 56#usize (v.toList.map fun b => ⟨b.toBitVec⟩) (by simp)
  have hb : toByteVector bs = v := by
    apply Vector.ext
    intro i hi
    rw [vector_byte _ _ hi, Array.getElem!_Nat_eq, Array.make_val,
      getElem!_pos _ _ (by simpa using hi), List.getElem_map, Vector.getElem_toList]
  obtain ⟨a, _, ha, ea⟩ := rust_from_bytes_mod_p_spec bs
  refine ⟨a, ha, ?_⟩
  rw [toField, ea, ← leBytes_toByteVector, hb,
    leBytes_toLEBytes (x.isLt.trans (by decide : p < 256^56))]
  exact Fin.ofNat_val_eq_self x


theorem decaf_valid (P : decaf.DecafPoint) :
    DecafProofs.ValidDecafRust P ↔
      OnCurveRust P ∧ ∃ R : edwards.EdwardsPoint, OnCurveRust R ∧
        ∃ D, edwards.EdwardsPoint.double R = ok D ∧ Decaf.DecafEq (toModelPoint P) (toModelPoint D) := by
  constructor
  · rintro ⟨hp, R, hr, he⟩
    obtain ⟨x, hx, ex⟩ := field_representative R.x
    obtain ⟨y, hy, ey⟩ := field_representative R.y
    obtain ⟨z, hz, ez⟩ := field_representative R.z
    let r : edwards.EdwardsPoint := ⟨x, y, z⟩
    have lm : toModelPoint r = R := by
      cases R
      simp only [r, toModelPoint, ex, ey, ez]
    have hv := (rust_edwards_from_extended_spec x y z field.FieldElement.ZERO).2.2 hx hy hz
    have h : OnCurveRust r := onCurveRust hv (lm.symm ▸ hr)
    obtain ⟨D, eD, _, hD⟩ := rust_edwards_double_onCurve r h
    refine ⟨hp, r, h, D, eD, ?_⟩
    rw [hD, lm]
    exact he
  · rintro ⟨hp, R, hr, D, eD, hD⟩
    obtain ⟨d, ed, _, ld⟩ := rust_edwards_double_onCurve R hr
    have eq := Result.ok_injective (eD.symm.trans ed)
    have goal : Decaf.DecafEq (toModelPoint P) (Edwards.double (toModelPoint R)) := by
      rw [← ld, ← eq]
      exact hD
    exact ⟨hp, toModelPoint R, hr.2, goal⟩

def byteSlice {n : Usize} (len : Usize) (bs : Array U8 n) (start : Nat) : Array U8 len :=
  Array.make len (List.ofFn fun i : Fin len.val => bs[start + i.val]!) (by simp)

private theorem slice_byte {n len : Usize} (bs : Array U8 n) (start j : Nat)
    (hj : j < len.val) : (byteSlice len bs start)[j]! = bs[start + j]! := by
  have hl : j < (List.ofFn fun k : Fin len.val => bs.val[start + k.val]!).length := by simpa using hj
  simp only [byteSlice, Array.getElem!_Nat_eq, Array.make_val]
  rw [getElem!_pos (List.ofFn fun i : Fin len.val => bs.val[start + i.val]!) j hl,
    List.getElem_ofFn]

theorem edwards_y (bs : Array U8 57#usize) :
    edwardsY bs = ScalarCompleteProofs.bytesToNat (byteSlice 56#usize bs 0) := by
  rw [← field_bytes, ← leBytes_toByteVector]
  unfold edwardsY
  rw [payload_match]
  intro i hi
  simpa only [Nat.zero_add] using slice_byte (len := 56#usize) bs 0 i hi

theorem canonical_edwards (bs : Array U8 57#usize) :
    CanonicalEdwardsEncoding bs ↔
      let y := ScalarCompleteProofs.bytesToNat (byteSlice 56#usize bs 0)
      y < p ∧ bs[56]!.val % 128 = 0 ∧
        ∃ x < p, (x ^ 2 + y ^ 2 + 39081 * x ^ 2 * y ^ 2) % p = 1 ∧
          (x = 0 → bs[56]!.val = 0) := by
  simp only [CanonicalEdwardsEncoding, edwards_y]
  refine and_congr_right fun hy => and_congr_right fun _ => ?_
  have square_eq (x : Fin p) (y : Nat) :
      ((-39081 : Fin p) * (Fin.ofNat p y) ^ 2 - 1) * x ^ 2 = (Fin.ofNat p y) ^ 2 - 1 ↔
        (x.val ^ 2 + y ^ 2 + 39081 * x.val ^ 2 * y ^ 2) % p = 1 := by
    have same (n : Nat) : n % p = 1 ↔ residue n = 1 :=
      (residue_eq (a := n) (b := 1)).symm
    rw [same]
    simp only [res_add, res_mul, res_pow, show residue 39081 = (39081 : Fin p) from rfl,
      show ∀ z : Fin p, residue z.val = z from Fin.ofNat_val_eq_self]
    change ((-39081 : Fin p) * residue y ^ 2 - 1) * x ^ 2 = residue y ^ 2 - 1 ↔ _
    generalize residue y = Y
    constructor <;> intro h <;> grobner
  have eq (x : Fin p) := square_eq x (ScalarCompleteProofs.bytesToNat (byteSlice 56#usize bs 0))
  constructor
  · rintro ⟨x, h, h0⟩
    exact ⟨x.val, x.isLt, (eq x).mp h, fun hz => h0 (Fin.ext hz)⟩
  · rintro ⟨x, hx, he, hz⟩
    exact ⟨⟨x, hx⟩, (eq ⟨x, hx⟩).mpr he, fun h => hz (congrArg Fin.val h)⟩

abbrev Coordinates := Coords
def coordinates (P : Coords) : Coordinates := P

def addCoordinates := Edwards.add
def doubleCoordinates := Edwards.double
def negateCoordinates := Edwards.neg
def mulCoordinates := scalarAction
def sameEdwards (P Q : Coordinates) : Prop := Edwards.ProjEq P Q
def sameDecaf (P Q : Coordinates) : Prop := Decaf.DecafEq P Q

theorem same_edwards (P Q : Coords) :
    Edwards.ProjEq P Q ↔ sameEdwards (coordinates P) (coordinates Q) := Iff.rfl

theorem same_decaf (P Q : Coords) :
    Decaf.DecafEq P Q ↔ sameDecaf (coordinates P) (coordinates Q) := Iff.rfl

theorem add_coordinates {P Q : Coords} (_hp : Edwards.OnCurve P) (_hq : Edwards.OnCurve Q) :
    coordinates (Edwards.add P Q) = addCoordinates (coordinates P) (coordinates Q) := rfl

theorem double_coordinates {P : Coords} (_hp : Edwards.OnCurve P) :
    coordinates (Edwards.double P) = doubleCoordinates (coordinates P) := rfl

theorem neg_coordinates {P : Coords} (_hp : Edwards.OnCurve P) :
    coordinates (Edwards.neg P) = negateCoordinates (coordinates P) := rfl

theorem mul_coordinates (n : Nat) {P : Coords} (_hp : Edwards.OnCurve P) :
    coordinates (scalarAction n P) = mulCoordinates n (coordinates P) := rfl

theorem compress_coordinates_congr {P Q : Coords}
    (_hp : Edwards.OnCurve P) (_hq : Edwards.OnCurve Q) (hc : coordinates P = coordinates Q) :
    Edwards.compress P = Edwards.compress Q := congrArg Edwards.compress hc

theorem point_coordinates (P : edwards.EdwardsPoint) :
    coordinates (toModelPoint P) =
      ⟨Fin.ofNat p (FieldProofs.toNatRust P.x), Fin.ofNat p (FieldProofs.toNatRust P.y),
       Fin.ofNat p (FieldProofs.toNatRust P.z)⟩ := rfl

theorem base_coordinates : coordinates Edwards.basepoint =
    ⟨224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
     298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660,
     1⟩ := rfl

theorem identity_coordinates : coordinates Edwards.identity = ⟨0, 1, 1⟩ := rfl

theorem basepoint_order :
    Edwards.ProjEq (scalarAction q Edwards.basepoint) Edwards.identity ∧
      ∀ m, 0 < m → m < q → ¬ Edwards.ProjEq (scalarAction m Edwards.basepoint) Edwards.identity :=
  ⟨basepoint_period, fun m hm hmq h =>
    (Nat.not_le_of_gt hmq) (Nat.le_of_dvd hm ((Edwards.basepoint_order_q m).mp h))⟩

theorem strict_key_order (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (h : ed448.VerifyingKey.is_strict_key vk = ok true) :
    Edwards.ProjEq (scalarAction q (toModelPoint vk.point)) Edwards.identity ∧
      ∀ m, 0 < m → m < q → ¬ Edwards.ProjEq (scalarAction m (toModelPoint vk.point)) Edwards.identity := by
  obtain ⟨b, eb, hb⟩ := Ed448Proofs.rust_ed448_is_strict_key_spec vk hv
  exact ⟨(hb.mp (Result.ok_injective (eb.symm.trans h))).2,
    Ed448Proofs.rust_ed448_strict_key_prime_order vk hv h⟩

theorem verify_equation (P R : edwards.EdwardsPoint) (s k : scalar.Scalar)
    (hp : OnCurveRust P) (hR : OnCurveRust R)
    (hs : ScalarProofs.ValidRust s) (hk : ScalarProofs.ValidRust k) (strict : Bool) :
    let lhs := mulCoordinates (ScalarProofs.toNatRust s) (coordinates Edwards.basepoint)
    let rhs := addCoordinates (coordinates (toModelPoint R))
      (mulCoordinates (ScalarProofs.toNatRust k) (coordinates (toModelPoint P)))
    ∃ res, ed448.verify_equation P R s k strict = ok res ∧
      (res = .Ok () ↔ if strict then sameEdwards lhs rhs else
        sameEdwards (doubleCoordinates (doubleCoordinates (addCoordinates lhs (negateCoordinates rhs))))
          (coordinates Edwards.identity)) := by
  have hl := scalarAction_onCurve (ScalarProofs.toNatRust s) Edwards.basepoint_onCurve
  have hK := scalarAction_onCurve (ScalarProofs.toNatRust k) hp.2
  have hr := Edwards.add_complete hR.2 hK
  have hD := Edwards.add_complete hl (Edwards.neg_onCurve hr)
  simpa only [same_edwards, double_coordinates (Edwards.double_complete hD), double_coordinates hD,
    add_coordinates hl (Edwards.neg_onCurve hr), neg_coordinates hr, add_coordinates hR.2 hK,
    mul_coordinates _ Edwards.basepoint_onCurve, mul_coordinates _ hp.2] using
      Ed448Proofs.rust_ed448_verify_equation_spec P R s k hp hR hs hk strict

theorem sign_verify_both (secret r k : scalar.Scalar)
    (hsecret : ScalarProofs.ValidRust secret) (hr : ScalarProofs.ValidRust r) (hk : ScalarProofs.ValidRust k) :
    ∃ vk R enc sig R' s,
      ed448.public_key_from_scalar secret = ok vk ∧ edwards.EdwardsPoint.mul_base r = ok R ∧
      edwards.EdwardsPoint.compress R = ok enc ∧ ed448.assemble_signature enc r k secret = ok sig ∧
      ed448.decode_signature sig = ok (.Ok (enc, R', s)) ∧
      ScalarProofs.toNatRust s =
        (ScalarProofs.toNatRust r + ScalarProofs.toNatRust k * ScalarProofs.toNatRust secret) % q ∧
      (∀ strict, ed448.verify_equation vk.point R' s k strict = ok (.Ok ())) ∧
      (ScalarProofs.toNatRust secret ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) := by
  obtain ⟨vk, R, enc, sig, R', s, ev, er, ee, es, ed, ef, ekey⟩ :=
    Ed448Proofs.rust_ed448_sign_verify_roundtrip secret r k hsecret hr hk false
  obtain ⟨sig', es', _, ns, _⟩ :=
    Ed448Proofs.rust_ed448_assemble_signature_spec enc r k secret hr hk hsecret
  have esig := Result.ok_injective (es'.symm.trans es)
  subst sig'
  obtain ⟨res, eres, _, _, hres⟩ := Ed448Proofs.rust_ed448_decode_signature_spec sig
  have eqRes := Result.ok_injective (eres.symm.trans ed)
  have ns' := (hres _ _ _ eqRes).2.2.2.2
  refine ⟨vk, R, enc, sig, R', s, ev, er, ee, es, ed, ns'.trans ns, ?_, ekey⟩
  intro strict
  cases strict
  · exact ef
  · obtain ⟨vk', T, enc', sig', T', s', ev', er', ee', es', ed', et, _⟩ :=
      Ed448Proofs.rust_ed448_sign_verify_roundtrip secret r k hsecret hr hk true
    have hv := Result.ok_injective (ev'.symm.trans ev)
    have hT := Result.ok_injective (er'.symm.trans er)
    subst vk' T
    have he := Result.ok_injective (ee'.symm.trans ee)
    subst enc'
    have hsig := Result.ok_injective (es'.symm.trans es)
    subst sig'
    have hd := Result.ok_injective (ed'.symm.trans ed)
    cases hd
    exact et

theorem dh_flag (secret : Array U8 56#usize) (peer : montgomery.MontgomeryPoint) :
    ∃ opt out, montgomery.diffie_hellman secret peer = ok opt ∧
      montgomery.x448 secret peer = ok out ∧ opt.value = out ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (opt.flag = 1#u8 ↔ out ≠ Array.repeat 56#usize 0#u8) := by
  obtain ⟨opt, out, e, ex, ev, _, _, h1, h0⟩ := MontgomeryProofs.rust_diffie_hellman_spec secret peer
  exact ⟨opt, out, e, ex, ev, by
    by_cases h : out = Array.repeat 56#usize 0#u8
    · exact Or.inl (h0.mpr h)
    · exact Or.inr (h1.mpr h), h1⟩

theorem scalar_mul_raw (a b : scalar.Scalar) :
    ∃ r, scalar.Scalar.mul a b = ok r ∧ ScalarProofs.ValidRust r ∧
      ScalarProofs.toNatRust r = ScalarProofs.toNatRust a * ScalarProofs.toNatRust b % q := by
  obtain ⟨w, ew, nw⟩ := ScalarProofs.spec_exists
    (schoolbook_spec (N := 15#usize) 0#usize 7#usize a b (by decide) (by decide) (by decide))
  change wideToNatRust w = decode (fun i => digit a (0 + i)) 7 * ScalarProofs.toNatRust b at nw
  simp only [Nat.zero_add] at nw
  change wideToNatRust w = ScalarProofs.toNatRust a * ScalarProofs.toNatRust b at nw
  have bound : wideToNatRust w < (2 ^ 64) ^ 14 := by
    rw [nw, Nat.pow_add (m := 7) (n := 7)]
    exact Nat.mul_lt_mul'' (prefix_lt a 7) (prefix_lt b 7)
  have top : w.val[14]!.val < 2 ^ 16 := by
    change decode (digit w) 15 < (2 ^ 64) ^ 14 at bound
    rw [decode] at bound
    change digit w 14 < 2 ^ 16
    omega
  obtain ⟨r, er, hv, nr⟩ := rust_scalar_reduce_wide_spec w top
  obtain ⟨_, hw⟩ := _root_.Array.Insts.ZeroizeZeroize.zeroize_succeeds
    (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨0#u64, rfl⟩) w
  exact ⟨r, by simp only [scalar.Scalar.mul, ew, er, hw, bind_ok], hv, nr.trans (congrArg (· % q) nw)⟩

theorem scalar_select (a b : scalar.Scalar) (c : U8) (hc : c = 0#u8 ∨ c = 1#u8) :
    scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b c =
      ok (if c = 1#u8 then b else a) := by
  obtain ⟨r, er, hx⟩ := rust_scalar_conditional_select_raw_spec a b c
  rw [er]
  congr 1
  apply FieldCompleteProofs.array_ext_of_reads
  intro i hi
  rcases hc with rfl | rfl
  · simpa only [Array.getElem!_Nat_eq, show (0#u8 == 1#u8) = false from rfl,
      show (0#u8 == 0#u8) = true from rfl, Bool.false_eq_true, ite_false, ite_true,
      show (0#u8 : U8) ≠ 1#u8 by decide] using hx i hi
  · simpa only [Array.getElem!_Nat_eq, show (1#u8 == 1#u8) = true from rfl,
      ite_true] using hx i hi

theorem edwards_add_coords (P Q : edwards.EdwardsPoint) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.add P Q = ok R ∧ OnCurveRust R ∧
      coordinates (toModelPoint R) = addCoordinates (coordinates (toModelPoint P)) (coordinates (toModelPoint Q)) := by
  obtain ⟨R, e, hv, he⟩ := rust_edwards_add_onCurve P Q hp hq
  exact ⟨R, e, hv, (congrArg coordinates he).trans (add_coordinates hp.2 hq.2)⟩

theorem edwards_double_coords (P : edwards.EdwardsPoint) (hp : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.double P = ok R ∧ OnCurveRust R ∧
      coordinates (toModelPoint R) = doubleCoordinates (coordinates (toModelPoint P)) := by
  obtain ⟨R, e, hv, he⟩ := rust_edwards_double_onCurve P hp
  exact ⟨R, e, hv, (congrArg coordinates he).trans (double_coordinates hp.2)⟩

theorem edwards_sub_coords (P Q : edwards.EdwardsPoint) (hp : OnCurveRust P) (hq : OnCurveRust Q) :
    ∃ R, edwards.EdwardsPoint.sub P Q = ok R ∧ OnCurveRust R ∧
      coordinates (toModelPoint R) = addCoordinates (coordinates (toModelPoint P)) (negateCoordinates (coordinates (toModelPoint Q))) := by
  obtain ⟨R, e, hR, he⟩ := rust_edwards_sub_spec P Q hp.1 hq.1
  have hneg := Edwards.neg_onCurve hq.2
  exact ⟨R, e, ⟨hR, he ▸ Edwards.add_complete hp.2 hneg⟩, by
    rw [he, add_coordinates hp.2 hneg, neg_coordinates hq.2]⟩

theorem edwards_neg_coords (P : edwards.EdwardsPoint) (hp : OnCurveRust P) :
    ∃ R, edwards.EdwardsPoint.Insts.CoreOpsArithNegEdwardsPoint.neg P = ok R ∧ OnCurveRust R ∧
      coordinates (toModelPoint R) = negateCoordinates (coordinates (toModelPoint P)) := by
  obtain ⟨R, e, hR, he⟩ := rust_edwards_neg_spec P hp.1
  exact ⟨R, e, ⟨hR, he ▸ Edwards.neg_onCurve hp.2⟩, (congrArg coordinates he).trans (neg_coordinates hp.2)⟩

theorem edwards_mul_coords (P : edwards.EdwardsPoint) (s : scalar.Scalar)
    (hp : OnCurveRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_scalar P s = ok R ∧ OnCurveRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (mulCoordinates (ScalarProofs.toNatRust s) (coordinates (toModelPoint P))) := by
  simpa only [same_edwards, mul_coordinates _ hp.2] using rust_edwards_mul_scalar_spec P s hp hs

theorem edwards_basepoint_coords :
    ∃ B, edwards.EdwardsPoint.BASEPOINT = ok B ∧ OnCurveRust B ∧ coordinates (toModelPoint B) = coordinates Edwards.basepoint ∧
      sameEdwards (mulCoordinates q (coordinates Edwards.basepoint)) (coordinates Edwards.identity) ∧
      ∀ m, 0 < m → m < q → ¬ sameEdwards (mulCoordinates m (coordinates Edwards.basepoint)) (coordinates Edwards.identity) := by
  obtain ⟨B, e, hB, he⟩ := rust_edwards_basepoint_spec
  exact ⟨B, e, hB, congrArg coordinates he, by
    simpa only [same_edwards, mul_coordinates _ Edwards.basepoint_onCurve] using basepoint_order⟩

theorem edwards_torsion_coords (P : edwards.EdwardsPoint) (hp : OnCurveRust P) :
    ∃ c, edwards.EdwardsPoint.is_torsion_free P = ok c ∧
      (c = 1#u8 ↔ sameEdwards (mulCoordinates q (coordinates (toModelPoint P))) (coordinates Edwards.identity)) ∧
      (c = 0#u8 ∨ c = 1#u8) := by
  simpa only [same_edwards, mul_coordinates _ hp.2] using rust_edwards_is_torsion_free_spec P hp

theorem decaf_generator_coords :
    DecafProofs.ValidDecafRust decaf.DecafPoint.GENERATOR ∧
      coordinates (toModelPoint decaf.DecafPoint.GENERATOR) = doubleCoordinates (coordinates Edwards.basepoint) ∧
      sameDecaf (mulCoordinates q (coordinates (toModelPoint decaf.DecafPoint.GENERATOR))) (coordinates Edwards.identity) ∧
      (∀ m, 0 < m → m < q → ¬ sameDecaf (mulCoordinates m (coordinates (toModelPoint decaf.DecafPoint.GENERATOR)))
        (coordinates Edwards.identity)) ∧
      decaf.DecafPoint.compress decaf.DecafPoint.GENERATOR = ok DecafProofs.rfc9496GeneratorBytes := by
  obtain ⟨h, he, period, exactOrder, enc⟩ := DecafProofs.rust_decaf_generator_spec
  exact ⟨h, (congrArg coordinates he).trans (double_coordinates Edwards.basepoint_onCurve),
    by simpa only [same_decaf, mul_coordinates _ h.1.2] using period,
    by simpa only [same_decaf, mul_coordinates _ h.1.2] using exactOrder, enc⟩

theorem decaf_add_coords (P Q : decaf.DecafPoint) (hp : DecafProofs.ValidDecafRust P)
    (hq : DecafProofs.ValidDecafRust Q) :
    ∃ R, decaf.DecafPoint.add P Q = ok R ∧ DecafProofs.ValidDecafRust R ∧
      coordinates (toModelPoint R) = addCoordinates (coordinates (toModelPoint P)) (coordinates (toModelPoint Q)) := by
  obtain ⟨R, e, hv, he⟩ := DecafProofs.rust_decaf_add_spec P Q hp hq
  exact ⟨R, e, hv, (congrArg coordinates he).trans (add_coordinates hp.1.2 hq.1.2)⟩

theorem decaf_sub_coords (P Q : decaf.DecafPoint) (hp : DecafProofs.ValidDecafRust P)
    (hq : DecafProofs.ValidDecafRust Q) :
    ∃ R, decaf.DecafPoint.sub P Q = ok R ∧ DecafProofs.ValidDecafRust R ∧
      coordinates (toModelPoint R) = addCoordinates (coordinates (toModelPoint P)) (negateCoordinates (coordinates (toModelPoint Q))) := by
  obtain ⟨R, e, hv, he⟩ := DecafProofs.rust_decaf_sub_spec P Q hp hq
  exact ⟨R, e, hv, by
    rw [he, add_coordinates hp.1.2 (Edwards.neg_onCurve hq.1.2), neg_coordinates hq.1.2]⟩

theorem decaf_double_coords (P : decaf.DecafPoint) (hp : DecafProofs.ValidDecafRust P) :
    ∃ R, decaf.DecafPoint.double P = ok R ∧ DecafProofs.ValidDecafRust R ∧
      coordinates (toModelPoint R) = doubleCoordinates (coordinates (toModelPoint P)) := by
  obtain ⟨R, e, hv, he⟩ := DecafProofs.rust_decaf_double_spec P hp
  exact ⟨R, e, hv, (congrArg coordinates he).trans (double_coordinates hp.1.2)⟩

theorem decaf_neg_coords (P : decaf.DecafPoint) (hp : DecafProofs.ValidDecafRust P) :
    ∃ R, decaf.DecafPoint.neg P = ok R ∧ DecafProofs.ValidDecafRust R ∧
      coordinates (toModelPoint R) = negateCoordinates (coordinates (toModelPoint P)) := by
  obtain ⟨R, e, hv, he⟩ := DecafProofs.rust_decaf_neg_spec P hp
  exact ⟨R, e, hv, (congrArg coordinates he).trans (neg_coordinates hp.1.2)⟩

theorem decaf_mul_coords (P : decaf.DecafPoint) (s : scalar.Scalar)
    (hp : DecafProofs.ValidDecafRust P) (hs : ScalarProofs.ValidRust s) :
    ∃ R, decaf.DecafPoint.mul_scalar P s = ok R ∧ DecafProofs.ValidDecafRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (mulCoordinates (ScalarProofs.toNatRust s) (coordinates (toModelPoint P))) := by
  simpa only [same_edwards, mul_coordinates _ hp.1.2] using DecafProofs.rust_decaf_mul_scalar_spec P s hp hs


theorem edwards_mul_base_coords (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, edwards.EdwardsPoint.mul_base s = ok R ∧ OnCurveRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (mulCoordinates (ScalarProofs.toNatRust s) (coordinates Edwards.basepoint)) := by
  simpa only [same_edwards, mul_coordinates _ Edwards.basepoint_onCurve] using
    rust_edwards_mul_base_spec s hs

theorem edwards_double_scalar_coords (a : scalar.Scalar) (P : edwards.EdwardsPoint) (b : scalar.Scalar)
    (hp : OnCurveRust P) (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, edwards.EdwardsPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ OnCurveRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (addCoordinates (mulCoordinates (ScalarProofs.toNatRust a) (coordinates (toModelPoint P)))
          (mulCoordinates (ScalarProofs.toNatRust b) (coordinates Edwards.basepoint))) := by
  simpa only [same_edwards, add_coordinates (scalarAction_onCurve _ hp.2)
    (scalarAction_onCurve _ Edwards.basepoint_onCurve), mul_coordinates _ hp.2,
    mul_coordinates _ Edwards.basepoint_onCurve] using
    rust_edwards_vartime_double_scalar_mul_basepoint_spec a P b hp ha hb

theorem decaf_mul_base_coords (s : scalar.Scalar) (hs : ScalarProofs.ValidRust s) :
    ∃ R, decaf.DecafPoint.mul_base s = ok R ∧ DecafProofs.ValidDecafRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (mulCoordinates (ScalarProofs.toNatRust s) (doubleCoordinates (coordinates Edwards.basepoint))) := by
  have hG : Edwards.OnCurve Decaf.generator := Edwards.double_complete Edwards.basepoint_onCurve
  have coordG : coordinates Decaf.generator = doubleCoordinates (coordinates Edwards.basepoint) :=
    double_coordinates Edwards.basepoint_onCurve
  simpa only [same_edwards, mul_coordinates _ hG, coordG] using
    DecafProofs.rust_decaf_mul_base_spec s hs

theorem decaf_double_scalar_coords (a : scalar.Scalar) (P : decaf.DecafPoint) (b : scalar.Scalar)
    (hp : DecafProofs.ValidDecafRust P) (ha : ScalarProofs.ValidRust a) (hb : ScalarProofs.ValidRust b) :
    ∃ R, decaf.DecafPoint.vartime_double_scalar_mul_basepoint a P b = ok R ∧ DecafProofs.ValidDecafRust R ∧
      sameEdwards (coordinates (toModelPoint R))
        (addCoordinates (mulCoordinates (ScalarProofs.toNatRust a) (coordinates (toModelPoint P)))
          (mulCoordinates (ScalarProofs.toNatRust b) (doubleCoordinates (coordinates Edwards.basepoint)))) := by
  have hG : Edwards.OnCurve Decaf.generator := Edwards.double_complete Edwards.basepoint_onCurve
  have coordG : coordinates Decaf.generator = doubleCoordinates (coordinates Edwards.basepoint) :=
    double_coordinates Edwards.basepoint_onCurve
  simpa only [same_edwards, add_coordinates (scalarAction_onCurve _ hp.1.2) (scalarAction_onCurve _ hG),
    mul_coordinates _ hp.1.2, mul_coordinates _ hG, coordG] using
    DecafProofs.rust_decaf_vartime_double_scalar_mul_basepoint_spec a P b hp ha hb


def sumCoordinates (scalars : Slice scalar.Scalar) (points : Slice edwards.EdwardsPoint) :
    Nat → Coordinates
  | 0 => coordinates Edwards.identity
  | n+1 => addCoordinates (sumCoordinates scalars points n)
      (mulCoordinates (ScalarProofs.toNatRust scalars.val[n]!) (coordinates (toModelPoint points.val[n]!)))

theorem multi_scalar_coordinates (scalars : Slice scalar.Scalar) (points : Slice edwards.EdwardsPoint)
    (n : Nat) (hp : ∀ i < n, OnCurveRust points.val[i]!) :
    coordinates (multiScalarPrefix scalars (fun i => points.val[i]!) n) =
      sumCoordinates scalars points n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have prefixCurve : Edwards.OnCurve (multiScalarPrefix scalars (fun i => points.val[i]!) n) :=
      multiScalarPrefix_onCurve scalars _ n (fun i h => hp i (Nat.lt_succ_of_lt h))
    have pointCurve := (hp n (Nat.lt_succ_self _)).2
    rw [multiScalarPrefix, sumCoordinates, add_coordinates prefixCurve
      (scalarAction_onCurve _ pointCurve), ih (fun k hk => hp k (Nat.lt_succ_of_lt hk)),
      mul_coordinates _ pointCurve]

theorem edwards_multiscalar_coords (scalars : Slice scalar.Scalar) (points : Slice edwards.EdwardsPoint)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, OnCurveRust points.val[i]!) :
    (edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, edwards.EdwardsPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        OnCurveRust R ∧ sameEdwards (coordinates (toModelPoint R))
          (sumCoordinates scalars points scalars.val.length)) := by
  obtain ⟨mismatch, result⟩ := rust_edwards_vartime_multiscalar_mul_spec scalars points hs hp
  refine ⟨mismatch, fun len => ?_⟩
  have valid : ∀ i < scalars.val.length, OnCurveRust points.val[i]! := fun i hi =>
    hp i (len ▸ hi)
  simpa only [multiScalarSum, same_edwards, multi_scalar_coordinates scalars points _ valid] using result len

theorem decaf_multiscalar_coords (scalars : Slice scalar.Scalar) (points : Slice decaf.DecafPoint)
    (hs : ∀ i < scalars.val.length, ScalarProofs.ValidRust scalars.val[i]!)
    (hp : ∀ i < points.val.length, DecafProofs.ValidDecafRust points.val[i]!) :
    (decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok none ↔
      scalars.val.length ≠ points.val.length) ∧
    (scalars.val.length = points.val.length →
      ∃ R, decaf.DecafPoint.vartime_multiscalar_mul scalars points = ok (some R) ∧
        DecafProofs.ValidDecafRust R ∧ sameEdwards (coordinates (toModelPoint R))
          (sumCoordinates scalars points scalars.val.length)) := by
  obtain ⟨mismatch, result⟩ := DecafProofs.rust_decaf_vartime_multiscalar_mul_spec scalars points hs hp
  refine ⟨mismatch, fun len => ?_⟩
  have valid : ∀ i < scalars.val.length, OnCurveRust points.val[i]! := fun i hi =>
    (hp i (len ▸ hi)).1
  simpa only [multiScalarSum, same_edwards, multi_scalar_coordinates scalars points _ valid] using result len

theorem decaf_decompress (bs : Array U8 56#usize) :
    ∃ opt, decaf.CompressedDecaf.decompress bs = ok opt ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) ∧
      (opt.flag = 1#u8 → FieldCompleteProofs.bytesToNat bs < p ∧ FieldCompleteProofs.bytesToNat bs % 2 = 0 ∧
        DecafProofs.ValidDecafRust opt.value ∧ decaf.DecafPoint.compress opt.value = ok bs) ∧
      (opt.flag = 0#u8 → decaf.DecafPoint.IDENTITY = ok opt.value ∧ DecafProofs.ValidDecafRust opt.value) := by
  obtain ⟨opt, e, bit, _, _, h1, h0⟩ := DecafProofs.rust_decaf_decompress_spec bs
  exact ⟨opt, e, bit, h1, h0⟩

theorem strict_key_coords (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (h : ed448.VerifyingKey.is_strict_key vk = ok true) :
    sameEdwards (mulCoordinates q (coordinates (toModelPoint vk.point))) (coordinates Edwards.identity) ∧
      ∀ m, 0 < m → m < q → ¬ sameEdwards (mulCoordinates m (coordinates (toModelPoint vk.point)))
        (coordinates Edwards.identity) := by
  simpa only [same_edwards, mul_coordinates _ hv.2] using strict_key_order vk hv h


open MontgomeryProofs (x448BasepointBytes clampArray clamp_array)
local notation "Bytes56" => Array U8 56#usize

def clampedBytes (k : Bytes56) : Bytes56 :=
  (k.set 0#usize (k[0]! &&& 0xfc#u8)).set 55#usize (k[55]! ||| 0x80#u8)

private theorem clamp_bytes (k : Bytes56) : clampArray k = clampedBytes k := by
  unfold clampArray clampedBytes
  exact congrArg (fun b => (k.set 0#usize (k[0]! &&& 0xfc#u8)).set 55#usize (b ||| 0x80#u8))
    (Array.getElem!_Nat_set_ne k 0#usize 55 _ (by decide))

theorem x448_main_curve (k u : Bytes56) (v : Fin p)
    (hv : v^2 = (Fin.ofNat p (ScalarCompleteProofs.bytesToNat u))^3 +
      156326 * (Fin.ofNat p (ScalarCompleteProofs.bytesToNat u))^2 + Fin.ofNat p (ScalarCompleteProofs.bytesToNat u)) :
    ∃ out, montgomery.x448 k u = ok out ∧
      ScalarCompleteProofs.bytesToNat out = (Montgomery.mU (Montgomery.mMul (ScalarCompleteProofs.bytesToNat
        ((k.set 0#usize (k[0]! &&& 0xfc#u8)).set 55#usize (k[55]! ||| 0x80#u8)))
        (.affine (Fin.ofNat p (ScalarCompleteProofs.bytesToNat u)) v hv))).val := by
  obtain ⟨out, er, _, hlt⟩ := MontgomeryProofs.rust_x448_spec k u
  let P := Montgomery.MPoint.affine (Fin.ofNat p (ScalarCompleteProofs.bytesToNat u)) v hv
  have h := MontgomeryProofs.rust_x448_curve_spec k u out er P (by rw [field_bytes]; rfl)
  rw [← clamp_array, clamp_bytes] at h
  simp only [field_bytes] at h
  refine ⟨out, er, ?_⟩
  have bound : ScalarCompleteProofs.bytesToNat out < p := field_bytes out ▸ hlt
  simpa only [residue, Fin.val_ofNat, Nat.mod_eq_of_lt bound, P, clampedBytes] using congrArg Fin.val h

abbrev Ladder := (Fin p × Fin p) × (Fin p × Fin p) × Bool

def swapLadder (b : Bool) (s : Ladder) : Ladder :=
  if b then (s.2.1, s.1, s.2.2) else s

def ladderRound (u : Fin p) (b : Bool) (state : Ladder) : Ladder :=
  let ((x₂, z₂), (x₃, z₃), _) := swapLadder (state.2.2 != b) state
  let a := x₂ + z₂
  let aa := a ^ 2
  let t := x₂ - z₂
  let bb := t ^ 2
  let e := aa - bb
  let da := (x₃ - z₃) * a
  let cb := (x₃ + z₃) * t
  ((aa * bb, e * (aa + e * 39081)), ((da + cb) ^ 2, u * (da - cb) ^ 2), b)

def ladderRounds (u : Fin p) (k : Nat) : Nat → Ladder → Ladder
  | 0, s => s
  | t + 1, s => ladderRounds u k t (ladderRound u (k.testBit t) s)

def finishLadder (s : Ladder) : Nat :=
  let r := swapLadder s.2.2 s
  (r.1.1 * r.1.2 ^ (p - 2)).val

def ladderOutput (k u : Bytes56) : Nat :=
  let x := residue (ScalarCompleteProofs.bytesToNat u)
  finishLadder (ladderRounds x (ScalarCompleteProofs.bytesToNat (clampedBytes k)) 448 ((1, 0), (x, 1), false))

private def ladderValues (s : Montgomery.LadderState) : Ladder :=
  ((s.x2, s.z2), (s.x3, s.z3), s.swap)

private theorem ladder_round (x : F) (s : Montgomery.LadderState) (b : Bool) :
    ladderValues (Montgomery.ladderRound x s b) = ladderRound x b (ladderValues s) := by
  cases s with
  | mk x₂ z₂ x₃ z₃ swap =>
    cases swap <;> cases b <;>
      simp [Montgomery.ladderRound, Montgomery.LadderState.cswap, Montgomery.ladderStep,
        ladderValues, ladderRound, swapLadder, Lean.Grind.CommSemiring.mul_comm (39081 : F)]

private theorem ladder_rounds (x : F) (k n : Nat) (s : Montgomery.LadderState) :
    ladderValues (Montgomery.ladderRounds k x n s) = ladderRounds x k n (ladderValues s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => rw [Montgomery.ladderRounds, ladderRounds, ih, ladder_round]

private theorem ladder_finish (s : Montgomery.LadderState) :
    (Montgomery.finishLadder s).val = finishLadder (ladderValues s) := by
  cases s with
  | mk x₂ z₂ x₃ z₃ swap =>
    cases swap <;> rfl

private theorem rfc_ladder (k u : Bytes56) :
    Montgomery.x448 (FieldProofs.bytesToNat k) (FieldProofs.bytesToNat u) = ladderOutput k u := by
  rw [Montgomery.x448, ladder_finish, ladder_rounds, ← clamp_array, clamp_bytes, field_bytes, field_bytes]
  rfl

theorem x448_ladder (k u : Bytes56) :
    ∃ out, montgomery.x448 k u = ok out ∧ ScalarCompleteProofs.bytesToNat out < p ∧
      ScalarCompleteProofs.bytesToNat out = ladderOutput k u := by
  obtain ⟨out, e, hm, hlt⟩ := MontgomeryProofs.rust_x448_spec k u
  exact ⟨out, e, field_bytes out ▸ hlt, (field_bytes out).symm.trans (hm.trans (rfc_ladder k u))⟩

theorem x448_base_ladder (k : Bytes56) :
    ∃ out, montgomery.x448_base k = ok out ∧ ScalarCompleteProofs.bytesToNat out < p ∧
      ScalarCompleteProofs.bytesToNat out = ladderOutput k x448BasepointBytes := by
  obtain ⟨out, e, _, hm, hlt⟩ := MontgomeryProofs.rust_x448_base_spec k
  rw [← MontgomeryProofs.x448_basepoint_value, rfc_ladder] at hm
  exact ⟨out, e, field_bytes out ▸ hlt, (field_bytes out).symm.trans hm⟩

/-- Mathematical SHAKE256 bytes agree with the Rust byte array at every index. -/
theorem shake256_output_bytes {N : Usize} (out : Array U8 N) (msg : List U8)
    (h : out.val =
      (Curve448Math.Shake256.shake256 (msg.map Shake256Proofs.toByte) N.val).map Shake256Proofs.fromByte) :
    out.val.map Shake256Proofs.toByte =
      Curve448Math.Shake256.shake256 (msg.map Shake256Proofs.toByte) N.val := by
  rw [h, List.map_map]
  exact List.map_id'' Shake256Proofs.toByte_fromByte _

/-- Interpret the output bytes of an extracted SHAKE256 computation that clears its sponge. -/
theorem shake256_result_bytes {N : Usize} (run : Result (shake256.Shake256 × Array U8 N))
    (msg : List U8)
    (h : ∃ out, run = ok (Shake256Proofs.empty, out) ∧
      out.val = (Curve448Math.Shake256.shake256 (msg.map Shake256Proofs.toByte) N.val).map
        Shake256Proofs.fromByte) :
    ∃ out, run = ok (Shake256Proofs.empty, out) ∧
      out.val.map Shake256Proofs.toByte =
        Curve448Math.Shake256.shake256 (msg.map Shake256Proofs.toByte) N.val := by
  obtain ⟨out, e, hbytes⟩ := h
  exact ⟨out, e, shake256_output_bytes out msg hbytes⟩

/-- Projective form of the public key derived from the pruned SHAKE256 digest. -/
theorem ed448_key_derivation (seed : Array U8 57#usize) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧ EdwardsProofs.OnCurveRust vk.point ∧
      sameEdwards (coordinates (toModelPoint vk.point))
        (mulCoordinates (Ed448Proofs.prunedSeed seed) (coordinates Edwards.basepoint)) ∧
      toModelBytes vk.bytes = Edwards.compress (scalarAction (Ed448Proofs.prunedSeed seed) Edwards.basepoint) ∧
      (ed448.VerifyingKey.is_strict_key vk = ok true ↔ Ed448Proofs.prunedSeed seed % q ≠ 0) := by
  simpa only [same_edwards, mul_coordinates _ Edwards.basepoint_onCurve] using
    Ed448Proofs.rust_ed448_signing_key_verifying_key_spec seed

end Curve448Core.ContractBridge
