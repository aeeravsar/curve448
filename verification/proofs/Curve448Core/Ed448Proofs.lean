import Curve448Core.EdwardsProofs
import Curve448Core.Shake256Proofs

open Aeneas Aeneas.Std Result ControlFlow
open Curve448Math curve448

namespace Curve448Core.Ed448Proofs

open EdwardsProofs
open FieldCompleteProofs (array_ext_of_reads)
open FieldProofs (index_ok loop_last loop_next next_index read_make read_repeat read_set update_ok)
open ScalarProofs (ValidRust toNatRust)
open ScalarCompleteProofs (bytesToNat rust_scalar_add_trait_spec rust_scalar_from_bytes_mod_order_spec
  rust_scalar_from_canonical_bytes_spec rust_scalar_mul_ref_trait_spec rust_scalar_to_bytes_spec)
open Edwards (OnCurve ProjEq)
open Edwards (scalarAction scalarAction_onCurve projEq_refl projEq_symm projEq_trans
  add_projEq_compat basepoint_period basepoint_reduce scalarAction_compat scalarAction_identity)

open FastEdwardsProofs

local notation "Point" => edwards.EdwardsPoint
local notation "Bytes56" => Array U8 56#usize
local notation "Bytes57" => Array U8 57#usize
local notation "Bytes114" => Array U8 114#usize

set_option maxRecDepth 3000
set_option maxHeartbeats 500000
set_option Elab.async false

/-! ### Public key decoding and strict validation -/

theorem rust_ed448_verifying_key_from_bytes_spec (bs : Bytes57) :
    ∃ res, ed448.VerifyingKey.from_bytes bs = ok res ∧
      ((∃ vk, res = .Ok vk) ↔ CanonicalEdwardsEncoding bs) ∧
      (res = .Err .InvalidPublicKey ↔ ¬ CanonicalEdwardsEncoding bs) ∧
      ∀ vk, res = .Ok vk → OnCurveRust vk.point ∧ vk.bytes = bs ∧
        edwards.EdwardsPoint.compress vk.point = ok bs := by
  obtain ⟨opt, ec, _, _, canonical, valid⟩ := rust_edwards_decompress_spec bs
  by_cases h : opt.flag = 1#u8
  · obtain ⟨onCurve, compress⟩ := valid h
    refine ⟨.Ok ⟨opt.value, bs⟩, ?_, ?_, ?_, ?_⟩
    · simp [ed448.VerifyingKey.from_bytes, ec, core.option.Option.Insts.CoreConvertFromCtOption.from,
        h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    · exact ⟨fun _ => canonical.mp h, fun _ => ⟨_, rfl⟩⟩
    · simp [canonical.mp h]
    · intro vk hv
      cases hv
      exact ⟨onCurve, rfl, compress⟩
  · refine ⟨.Err .InvalidPublicKey, ?_, ?_, ?_, ?_⟩
    · simp [ed448.VerifyingKey.from_bytes, ec, core.option.Option.Insts.CoreConvertFromCtOption.from,
        h, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, bind_ok]
    · simp [← canonical, h]
    · simp [← canonical, h]
    · simp

private theorem torsion_free_flag (P : Point) (hp : OnCurveRust P) :
    ∃ c, edwards.EdwardsPoint.is_torsion_free P = ok c ∧ (c = 0#u8 ∨ c = 1#u8) := by
  obtain ⟨c, ec, _, bit⟩ := rust_edwards_is_torsion_free_spec P hp
  exact ⟨c, ec, bit⟩

theorem rust_ed448_is_strict_key_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point) :
    ∃ b, ed448.VerifyingKey.is_strict_key vk = ok b ∧
      (b = true ↔ ¬ ProjEq (toModelPoint vk.point) Edwards.identity ∧
        ProjEq (scalarAction q (toModelPoint vk.point)) Edwards.identity) := by
  obtain ⟨I, ei, hi, li⟩ := rust_edwards_identity_spec
  obtain ⟨c, ec, hc, _⟩ := rust_edwards_is_torsion_free_spec vk.point hv
  obtain ⟨c', ec', bit⟩ := torsion_free_flag vk.point hv
  have eflag : c' = c := Result.ok_injective (ec'.symm.trans ec)
  subst c'
  have ee := rust_edwards_ct_eq_spec vk.point I hv hi
  rw [li] at ee
  simp only [ed448.VerifyingKey.is_strict_key, ei, ee, ec, bind_ok]
  simp only [subtle.Choice.Insts.CoreOpsBitNotChoice.not,
    subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor, Bool.Insts.CoreConvertFromChoice.from,
    bind_ok]
  by_cases he : ProjEq (toModelPoint vk.point) Edwards.identity
  · rw [ite_eq_left he]
    rcases bit with rfl | rfl
    · exact ⟨false, rfl, by simp [he]⟩
    · exact ⟨false, rfl, by simp [he]⟩
  · rw [ite_eq_right he]
    rcases bit with rfl | rfl
    · exact ⟨false, rfl, by simp [he, ← hc]⟩
    · exact ⟨true, rfl, by simp [he, ← hc]⟩

private theorem annihilator_multiple {P : Edwards.Coords} (hp : OnCurve P)
    {d : Nat} (hd : ProjEq (scalarAction d P) Edwards.identity) (n : Nat) :
    ProjEq (scalarAction (n * d) P) Edwards.identity := by
  have h := scalarAction_onCurve d hp
  have hi := Edwards.identity_onCurve
  exact projEq_trans (scalarAction_onCurve n h) (Edwards.scalarAction_mul n d hp)
    (projEq_trans (scalarAction_onCurve n hi) (scalarAction_compat n h hi hd)
      (scalarAction_identity n))

theorem prime_order {P : Edwards.Coords} (hp : OnCurve P)
    (hn : ¬ ProjEq P Edwards.identity) (hq : ProjEq (scalarAction q P) Edwards.identity)
    (m : Nat) (hm : 0 < m) (hmq : m < q) :
    ¬ ProjEq (scalarAction m P) Edwards.identity :=
  fun h => (Nat.not_le_of_gt hmq) (Nat.le_of_dvd hm ((Edwards.primeOrder hp hn hq m).mp h))

theorem rust_ed448_strict_key_prime_order (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (h : ed448.VerifyingKey.is_strict_key vk = ok true) (m : Nat) (hm : 0 < m) (hmq : m < q) :
    ¬ ProjEq (scalarAction m (toModelPoint vk.point)) Edwards.identity := by
  obtain ⟨b, eb, hb⟩ := rust_ed448_is_strict_key_spec vk hv
  obtain ⟨hn, hq⟩ := hb.mp (Result.ok_injective (eb.symm.trans h))
  exact prime_order hv.2 hn hq m hm hmq

theorem rust_ed448_public_key_from_scalar_spec (s : scalar.Scalar) (hs : ValidRust s) :
    ∃ vk, ed448.public_key_from_scalar s = ok vk ∧ OnCurveRust vk.point ∧
      ProjEq (toModelPoint vk.point) (scalarAction (toNatRust s) Edwards.basepoint) ∧
      edwards.EdwardsPoint.compress vk.point = ok vk.bytes ∧
      (toNatRust s ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) := by
  obtain ⟨P, ep, hp, lp⟩ := rust_edwards_mul_base_spec s hs
  obtain ⟨bs, eb, _⟩ := rust_edwards_compress_spec P hp
  refine ⟨⟨P, bs⟩, by simp only [ed448.public_key_from_scalar, ep, eb, bind_ok], hp, lp, eb, ?_⟩
  intro hn
  obtain ⟨b, ec, hc⟩ := rust_ed448_is_strict_key_spec ⟨P, bs⟩ hp
  have hb := Edwards.basepoint_onCurve
  have hS := scalarAction_onCurve (toNatRust s) hb
  have nonzero : ¬ ProjEq (toModelPoint P) Edwards.identity := by
    intro h
    exact prime_order hb (by unfold ProjEq; decide : ¬ ProjEq Edwards.basepoint Edwards.identity) basepoint_period _ (Nat.pos_of_ne_zero hn) hs
      (projEq_trans hp.2 (projEq_symm lp) h)
  have period : ProjEq (scalarAction q (toModelPoint P)) Edwards.identity := by
    refine projEq_trans (scalarAction_onCurve q hS) (scalarAction_compat q hp.2 hS lp) ?_
    refine projEq_trans (scalarAction_onCurve (q * toNatRust s) hb)
      (projEq_symm (Edwards.scalarAction_mul q (toNatRust s) hb)) ?_
    rw [Nat.mul_comm]
    exact annihilator_multiple hb basepoint_period _
  exact ec.trans (congrArg ok (hc.mpr ⟨nonzero, period⟩))

/-! ### Byte copies used by seed expansion and signatures -/

/-- Take a fixed-length, consecutive slice of a Rust byte array. -/
def byteSlice {n : Usize} (len : Usize) (bs : Array U8 n) (start : Nat) : Array U8 len :=
  Array.make len (List.ofFn fun i : Fin len.val => bs[start + i.val]!) (by simp)

private theorem slice_byte {n len : Usize} (bs : Array U8 n) (start j : Nat)
    (hj : j < len.val) : (byteSlice len bs start)[j]! = bs[start + j]! := by
  unfold byteSlice
  rw [read_make, getElem!_pos _ _ (by simpa using hj), List.getElem_ofFn]

private def Copied {n : Usize} (out : Array U8 n) (offset : Nat)
    (source : Nat → U8) (count : Nat) : Prop :=
  ∀ j < count, out[offset + j]! = source j

private theorem copied_next {n : Usize} {out : Array U8 n} {offset count : Nat}
    {source : Nat → U8} {pos : Usize} (h : Copied out offset source count)
    (he : pos.val = offset + count) (hb : pos.val < n.val) :
    Copied (out.set pos (source count)) offset source (count + 1) := by
  intro j hj
  by_cases eq : j = count
  · subst j
    exact read_set _ _ _ _ he (he ▸ hb)
  · rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
    exact h j (by omega)

private theorem run_copy_loop {A B S : Type} (body : A → Result (ControlFlow A B))
    (state : S → Usize → A) (finish : S → B) (copied : S → Nat → Prop)
    (step : ∀ out i, i.val < 56 → copied out i.val → ∃ out' j, j.val = i.val + 1 ∧
      body (state out i) = ok (cont (state out' j)) ∧ copied out' j.val)
    (stop : ∀ out i, ¬ i.val < 56 → body (state out i) = ok (done (finish out)))
    (out : S) (i : Usize) (hi : i.val ≤ 56) (pre : copied out i.val) :
    ∃ r, loop body (state out i) = ok (finish r) ∧ copied r 56 := by
  by_cases h : i.val < 56
  · obtain ⟨out', j, hj, ej, cj⟩ := step out i h pre
    obtain ⟨r, er, hr⟩ := run_copy_loop body state finish copied step stop
      out' j (by omega) cj
    exact ⟨r, loop_next ej er, hr⟩
  · have eq : i.val = 56 := by omega
    exact ⟨out, loop_last (stop out i h), eq ▸ pre⟩
termination_by 56 - i.val

private theorem upper_offset (i : Usize) (hi : i.val < 56) :
    ∃ j : Usize, 57#usize + i = ok j ∧ j.val = 57 + i.val := by
  have h : (57#usize).val + i.val ≤ UScalar.cMax .Usize := by
    change 57 + i.val ≤ UScalar.cMax .Usize
    exact Nat.le_trans (by omega : 57 + i.val ≤ 112) (by decide)
  exact ⟨_, next_index 57#usize i h, rfl⟩

private theorem split_payload {n m : Usize} (hn : 56 ≤ n.val) (hm : 56 ≤ m.val)
    {A B : Type} (body : A → Result (ControlFlow A B))
    (state : Array U8 n × Array U8 m → Usize → A) (finish : Array U8 n × Array U8 m → B)
    (hash : Bytes114) (left : Array U8 n) (right : Array U8 m)
    (step : ∀ a b i j k, i.val < 56 → j.val = 57 + i.val →
      57#usize + i = ok j → i + 1#usize = ok k →
      body (state (a, b) i) =
        ok (cont (state (a.set i hash[i.val]!, b.set i hash[j.val]!) k)))
    (stop : ∀ out i, ¬ i.val < 56 → body (state out i) = ok (done (finish out))) :
    ∃ a b, loop body (state (left, right) 0#usize) = ok (finish (a, b)) ∧
      Copied a 0 (fun j => hash[j]!) 56 ∧ Copied b 0 (fun j => hash[57 + j]!) 56 := by
  let inv := fun (out : Array U8 n × Array U8 m) i =>
    Copied out.1 0 (fun j => hash[j]!) i ∧ Copied out.2 0 (fun j => hash[57 + j]!) i
  have ⟨out, e, h⟩ := run_copy_loop body state finish inv (by
    rintro ⟨a, b⟩ i hi ⟨ha, hb⟩
    obtain ⟨j, ej, hj⟩ := upper_offset i hi
    obtain ⟨k, ek, hk⟩ := next_byte_index i (by omega)
    refine ⟨_, k, hk, step a b i j k hi hj ej ek, ?_⟩
    rw [hk, hj]
    exact ⟨copied_next ha (Nat.zero_add _).symm (by omega),
      copied_next hb (Nat.zero_add _).symm (by omega)⟩)
    stop (left, right) 0#usize (by decide) ⟨fun _ h => (Nat.not_lt_zero _ h).elim,
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  exact ⟨out.1, out.2, e, h⟩

private theorem split_seed_hash (hash : Bytes114) (pruned : Bytes56) (prefixBytes : Bytes57) :
    ed448.split_seed_hash hash pruned prefixBytes =
      ok (byteSlice 56#usize hash 0, byteSlice 57#usize hash 57) := by
  obtain ⟨a, b, e, ha, hb⟩ := split_payload (by decide) (by decide)
    (fun (p, f, i) => ed448.split_seed_hash_loop.body hash p f i)
    (fun (p, f) i => (p, f, i)) id hash pruned prefixBytes (by
      intro a b i j k hi hj ej ek
      have hhash : i.val < (114#usize).val := by change i.val < 114; omega
      have hoff : j.val < (114#usize).val := by change j.val < 114; omega
      have hp : i.val < (57#usize).val := by change i.val < 57; omega
      simp only [ed448.split_seed_hash_loop.body, show i < 56#usize from hi, ite_true,
        index_ok hash i hhash, update_ok a i _ hi, ej, index_ok hash j hoff,
        update_ok b i _ hp, ek, bind_ok])
    (by
      rintro ⟨a, b⟩ i hi
      simp only [ed448.split_seed_hash_loop.body, show ¬ i < 56#usize from hi, ite_false, id_eq])
  have ea : a = byteSlice 56#usize hash 0 := by
    apply array_ext_of_reads
    intro j hj
    rw [slice_byte hash 0 j hj]
    simpa only [Nat.zero_add] using ha j hj
  have eb : b.set 56#usize hash[113]! = byteSlice 57#usize hash 57 := by
    apply array_ext_of_reads
    intro j hj
    rw [slice_byte hash 57 j hj]
    by_cases he : j = 56
    · subst j
      exact read_set _ _ _ _ rfl (by decide)
    · rw [Array.getElem!_Nat_set_ne _ 56#usize j _ (show 56 ≠ j from Ne.symm he)]
      simpa only [Nat.zero_add] using hb j (by change j < 57 at hj; omega)
  rw [ed448.split_seed_hash, ed448.split_seed_hash_loop, e]
  simp only [id_eq, bind_ok, uncurry]
  have eRead : Array.index_usize hash 113#usize = ok hash[113]! :=
    index_ok hash 113#usize (by decide)
  rw [eRead, bind_ok, update_ok b 56#usize _ (by decide), bind_ok, ea, eb]

theorem rust_ed448_expand_seed_hash_spec (hash : Bytes114) :
    ∃ scalar_z prefix_z hash', ed448.expand_seed_hash hash = ok ((scalar_z, prefix_z), hash') ∧
      hash'[0]! = (hash[0]! &&& 0xfc#u8) ∧ hash'[55]! = (hash[55]! ||| 0x80#u8) ∧
      hash'[56]! = 0#u8 ∧
      (∀ i < 114, i ≠ 0 → i ≠ 55 → i ≠ 56 → hash'[i]! = hash[i]!) ∧
      ValidRust scalar_z.value ∧
      toNatRust scalar_z.value = bytesToNat (byteSlice 56#usize hash' 0) % q ∧
      prefix_z.value = byteSlice 57#usize hash 57 := by
  let hash1 := hash.set 0#usize (hash[0]! &&& 0xfc#u8)
  let hash2 := hash1.set 55#usize (hash[55]! ||| 0x80#u8)
  let hash' := hash2.set 56#usize 0#u8
  have h55 : hash1[55]! = hash[55]! := Array.getElem!_Nat_set_ne _ _ _ _ (by decide)
  have hp : byteSlice 57#usize hash' 57 = byteSlice 57#usize hash 57 := by
    apply array_ext_of_reads
    intro j hj
    rw [slice_byte hash' 57 j hj, slice_byte hash 57 j hj]
    dsimp only [hash', hash2, hash1]
    rw [Array.getElem!_Nat_set_ne _ 56#usize (57 + j) _ (show 56 ≠ 57 + j by omega),
      Array.getElem!_Nat_set_ne _ 55#usize (57 + j) _ (show 55 ≠ 57 + j by omega),
      Array.getElem!_Nat_set_ne _ 0#usize (57 + j) _ (show 0 ≠ 57 + j by omega)]
  obtain ⟨s, es, hs, ns⟩ := rust_scalar_from_bytes_mod_order_spec (byteSlice 56#usize hash' 0)
  refine ⟨⟨s⟩, ⟨byteSlice 57#usize hash' 57⟩, hash', ?_, ?_, ?_, ?_, ?_, hs, ns, hp⟩
  · have e0 : Array.update hash 0#usize (hash[0]! &&& 0xfc#u8) = ok hash1 :=
      update_ok _ _ _ (by decide)
    have e55 : Array.update hash1 55#usize (hash[55]! ||| 0x80#u8) = ok hash2 :=
      update_ok _ _ _ (by decide)
    have e56 : Array.update hash2 56#usize 0#u8 = ok hash' := update_ok _ _ _ (by decide)
    simp only [ed448.expand_seed_hash, index_ok hash 0#usize (by decide),
      index_ok hash1 55#usize (by decide), show (0#usize).val = 0 from rfl,
      show (55#usize).val = 55 from rfl, lift, e0, h55, e55, e56, bind_ok,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, uncurry, split_seed_hash hash', es]
  · dsimp only [hash', hash2, hash1]
    rw [Array.getElem!_Nat_set_ne _ 56#usize 0 _ (by decide),
      Array.getElem!_Nat_set_ne _ 55#usize 0 _ (by decide)]
    exact read_set _ _ _ _ rfl (by decide)
  · dsimp only [hash', hash2]
    rw [Array.getElem!_Nat_set_ne _ 56#usize 55 _ (by decide)]
    exact read_set _ _ _ _ rfl (by decide)
  · exact read_set _ _ _ _ rfl (by decide)
  · intro i _ h0 h55' h56
    dsimp only [hash', hash2, hash1]
    rw [Array.getElem!_Nat_set_ne _ 56#usize i _ (show 56 ≠ i by omega),
      Array.getElem!_Nat_set_ne _ 55#usize i _ (show 55 ≠ i by omega),
      Array.getElem!_Nat_set_ne _ 0#usize i _ (show 0 ≠ i by omega)]

/-! ### Signature encoding and decoding -/

private theorem assemble_signature_loop (er : Bytes57) (es : Bytes56) (initial : Bytes114) :
    ∃ bytes, ed448.assemble_signature_loop er es initial 0#usize = ok bytes ∧
      Copied bytes 0 (fun j => er[j]!) 56 ∧ Copied bytes 57 (fun j => es[j]!) 56 ∧
      bytes[113]! = initial[113]! := by
  unfold ed448.assemble_signature_loop
  let inv := fun (out : Bytes114) i =>
    Copied out 0 (fun j => er[j]!) i ∧ Copied out 57 (fun j => es[j]!) i ∧
      out[113]! = initial[113]!
  apply run_copy_loop _ (fun out i => (out, i)) id inv
  · rintro out i hi ⟨hr, hs, ht⟩
    obtain ⟨j, ej, hj⟩ := upper_offset i hi
    obtain ⟨k, ek, hk⟩ := next_byte_index i (by omega)
    have hir : i.val < (57#usize).val := by change i.val < 57; omega
    have hio : i.val < (114#usize).val := by change i.val < 114; omega
    have hjo : j.val < (114#usize).val := by change j.val < 114; omega
    let out' := out.set i er[i.val]!
    let out'' := out'.set j es[i.val]!
    refine ⟨out'', k, hk, ?_, ?_⟩
    · simp only [ed448.assemble_signature_loop.body, show i < 56#usize from hi, ite_true,
        index_ok er i hir, update_ok out i _ hio, index_ok es i hi, ej,
        update_ok out' j _ hjo, ek, bind_ok, out', out'']
    · change Copied out'' 0 _ k.val ∧ Copied out'' 57 _ k.val ∧ _
      rw [hk]
      have hr' := copied_next hr (Nat.zero_add _).symm hio
      have hs' : Copied out' 57 (fun j => es[j]!) i.val := by
        intro l hl
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (show i.val ≠ 57 + l by omega)]
        exact hs l hl
      refine ⟨?_, copied_next hs' hj hjo, ?_⟩
      · intro l hl
        change (out'.set j es[i.val]!)[0 + l]! = _
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega)]
        exact hr' l hl
      · change (out'.set j es[i.val]!)[113]! = _
        rw [Array.getElem!_Nat_set_ne _ _ _ _ (by omega),
          Array.getElem!_Nat_set_ne _ _ _ _ (by omega), ht]
  · intro out i hi
    simp only [ed448.assemble_signature_loop.body, show ¬ i < 56#usize from hi, ite_false, id_eq]
  · decide
  · exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ h => (Nat.not_lt_zero _ h).elim, rfl⟩

theorem rust_ed448_assemble_signature_spec (encoded_r : Bytes57) (r k secret : scalar.Scalar)
    (hr : ValidRust r) (hk : ValidRust k) (hsecret : ValidRust secret) :
    ∃ sig, ed448.assemble_signature encoded_r r k secret = ok sig ∧
      byteSlice 57#usize sig 0 = encoded_r ∧
      bytesToNat (byteSlice 56#usize sig 57) =
        (toNatRust r + toNatRust k * toNatRust secret) % q ∧ sig[113]! = 0#u8 := by
  obtain ⟨prod, ep, hp, np⟩ := rust_scalar_mul_ref_trait_spec hk hsecret
  obtain ⟨s, eS, _, nS⟩ := rust_scalar_add_trait_spec hr hp
  obtain ⟨es, e, ns⟩ := rust_scalar_to_bytes_spec s
  obtain ⟨out, eout, hR, hS, ht⟩ := assemble_signature_loop encoded_r es (Array.repeat 114#usize 0#u8)
  let sig := out.set 56#usize encoded_r[56]!
  have hscalar : byteSlice 56#usize sig 57 = es := by
    apply array_ext_of_reads
    intro j hj
    rw [slice_byte sig 57 j hj, Array.getElem!_Nat_set_ne _ 56#usize (57 + j) _ (show 56 ≠ 57 + j by omega)]
    exact hS j hj
  refine ⟨sig, ?_, ?_, ?_, ?_⟩
  · simp only [ed448.assemble_signature, ep, eS, e, eout, bind_ok,
      index_ok encoded_r 56#usize (by decide), update_ok out 56#usize _ (by decide), sig,
      show (56#usize).val = 56 from rfl]
  · apply array_ext_of_reads
    intro j hj
    rw [slice_byte sig 0 j hj, Nat.zero_add]
    by_cases he : j = 56
    · subst j
      exact read_set _ _ _ _ rfl (by decide)
    · rw [Array.getElem!_Nat_set_ne _ 56#usize j _ (show 56 ≠ j from Ne.symm he)]
      simpa only [Nat.zero_add] using hR j (by change j < 57 at hj; omega)
  · rw [hscalar, ns, nS, np, Nat.add_mod_mod]
  · rw [Array.getElem!_Nat_set_ne _ 56#usize 113 _ (by decide), ht]
    exact read_repeat _ _ (by decide)

private theorem decode_signature_loop (sig : ed448.Signature)
    (encoded_r : Bytes57) (encoded_s : Bytes56) :
    ∃ out, ed448.decode_signature_loop sig encoded_r encoded_s 0#usize =
      ok (sig, out, byteSlice 56#usize sig 57) ∧
      out.set 56#usize sig[56]! = byteSlice 57#usize sig 0 := by
  obtain ⟨a, b, e, ha, hb⟩ := split_payload (by decide) (by decide)
    (fun (signature, r, s, i) => ed448.decode_signature_loop.body signature r s i)
    (fun (r, s) i => (sig, r, s, i)) (fun (r, s) => (sig, r, s)) sig encoded_r encoded_s (by
      intro a b i j k hi hj ej ek
      have hhash : i.val < (114#usize).val := by change i.val < 114; omega
      have hoff : j.val < (114#usize).val := by change j.val < 114; omega
      have hp : i.val < (57#usize).val := by change i.val < 57; omega
      simp only [ed448.decode_signature_loop.body, show i < 56#usize from hi, ite_true,
        index_ok sig i hhash, update_ok a i _ hp, ej, index_ok sig j hoff,
        update_ok b i _ hi, ek, bind_ok])
    (by
      rintro ⟨a, b⟩ i hi
      simp only [ed448.decode_signature_loop.body, show ¬ i < 56#usize from hi, ite_false])
  have eb : b = byteSlice 56#usize sig 57 := by
    apply array_ext_of_reads
    intro j hj
    rw [slice_byte sig 57 j hj]
    simpa only [Nat.zero_add] using hb j hj
  refine ⟨a, by simpa only [ed448.decode_signature_loop, eb] using e, ?_⟩
  apply array_ext_of_reads
  intro j hj
  rw [slice_byte sig 0 j hj, Nat.zero_add]
  by_cases he : j = 56
  · subst j
    exact read_set _ _ _ _ rfl (by decide)
  · rw [Array.getElem!_Nat_set_ne _ 56#usize j _ (show 56 ≠ j from Ne.symm he)]
    simpa only [Nat.zero_add] using ha j (by change j < 57 at hj; omega)

private theorem decode_signature_model_spec (sig : ed448.Signature) :
    let encoded_r := byteSlice 57#usize sig 0
    let encoded_s := byteSlice 56#usize sig 57
    ∃ res, ed448.decode_signature sig = ok res ∧
      ((∃ R s, res = .Ok (encoded_r, R, s)) ↔
        CanonicalEdwardsEncoding encoded_r ∧ sig[113]! = 0#u8 ∧ bytesToNat encoded_s < q) ∧
      (res = .Err .InvalidSignature ↔
        ¬ (CanonicalEdwardsEncoding encoded_r ∧ sig[113]! = 0#u8 ∧ bytesToNat encoded_s < q)) ∧
      ∀ enc_r R s, res = .Ok (enc_r, R, s) → enc_r = encoded_r ∧ OnCurveRust R ∧
        edwards.EdwardsPoint.compress R = ok enc_r ∧ ValidRust s ∧
        toNatRust s = bytesToNat encoded_s ∧
        Edwards.decompress (toModelBytes encoded_r) = some (toModelPoint R) := by
  let encoded_r := byteSlice 57#usize sig 0
  let encoded_s := byteSlice 56#usize sig 57
  obtain ⟨out, eo, er⟩ := decode_signature_loop sig
    (Array.repeat 57#usize 0#u8) (Array.repeat 56#usize 0#u8)
  obtain ⟨R, eR, _, modelR, canonical, valid⟩ := rust_edwards_decompress_spec encoded_r
  obtain ⟨S, eS, le, hs, ns, _⟩ := rust_scalar_from_canonical_bytes_spec encoded_s
  have readR : Array.update out 56#usize sig[56]! = ok encoded_r :=
    (update_ok out 56#usize _ (by decide)).trans (congrArg ok er)
  have eReadR : Array.index_usize sig 56#usize = ok sig[56]! :=
    index_ok sig 56#usize (by decide)
  have eReadT : Array.index_usize sig 113#usize = ok sig[113]! :=
    index_ok sig 113#usize (by decide)
  have eval : ed448.decode_signature sig =
      ok (if R.flag = 1#u8 ∧ sig[113]! = 0#u8 ∧ S.flag = 1#u8 then
        .Ok (encoded_r, R.value, S.value) else .Err .InvalidSignature) := by
    rw [ed448.decode_signature, eo, bind_ok]
    simp only [uncurry, eReadR, bind_ok, readR, eR]
    by_cases hR : R.flag = 1#u8
    · simp only [core.option.Option.Insts.CoreConvertFromCtOption.from, hR, beq_self_eq_true,
        ite_true, bind_ok, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        eReadT, true_and]
      by_cases ht : sig[113]! = 0#u8
      · have eScalar : scalar.Scalar.from_canonical_bytes (byteSlice 56#usize sig 57) = ok S := eS
        simp only [ht, bne_self_eq_false, Bool.false_eq_true, ite_false, true_and,
          eScalar, bind_ok]
        by_cases hS : S.flag = 1#u8
        · simp [hS]
        · simp [hS, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
            core.convert.FromSame.from]
      · have hne : (sig[113]! != 0#u8) = true := bne_iff_ne.mpr ht
        simp only [hne, ite_true, ht, false_and, ite_false]
    · simp [hR, core.option.Option.Insts.CoreConvertFromCtOption.from, core.option.Option.ok_or,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  by_cases h : CanonicalEdwardsEncoding encoded_r ∧ sig[113]! = 0#u8 ∧ bytesToNat encoded_s < q
  · obtain ⟨hr, ht, hl⟩ := h
    have hR := canonical.mpr hr
    have hS := le.mpr hl
    obtain ⟨onCurve, compress⟩ := valid hR
    rw [ite_eq_left ⟨hR, ht, hS⟩] at eval
    refine ⟨.Ok (encoded_r, R.value, S.value), eval, ?_, ?_, ?_⟩
    · exact ⟨fun _ => ⟨hr, ht, hl⟩, fun _ => ⟨_, _, rfl⟩⟩
    · constructor
      · intro e
        cases e
      · exact fun hn => (hn ⟨hr, ht, hl⟩).elim
    · intro enc_r R' s he
      cases he
      exact ⟨rfl, onCurve, compress, hs, ns hl, by simpa only [hR, ite_true] using modelR.symm⟩
  · rw [ite_eq_right (fun e : R.flag = 1#u8 ∧ sig[113]! = 0#u8 ∧ S.flag = 1#u8 =>
      h ⟨canonical.mp e.1, e.2.1, le.mp e.2.2⟩)] at eval
    exact ⟨.Err .InvalidSignature, eval, ⟨by simp, fun hc => (h hc).elim⟩,
      ⟨fun _ => h, fun _ => rfl⟩, by simp⟩

theorem rust_ed448_decode_signature_spec (sig : ed448.Signature) :
    let encoded_r := byteSlice 57#usize sig 0
    let encoded_s := byteSlice 56#usize sig 57
    ∃ res, ed448.decode_signature sig = ok res ∧
      ((∃ R s, res = .Ok (encoded_r, R, s)) ↔
        CanonicalEdwardsEncoding encoded_r ∧ sig[113]! = 0#u8 ∧ bytesToNat encoded_s < q) ∧
      (res = .Err .InvalidSignature ↔
        ¬ (CanonicalEdwardsEncoding encoded_r ∧ sig[113]! = 0#u8 ∧ bytesToNat encoded_s < q)) ∧
      ∀ enc_r R s, res = .Ok (enc_r, R, s) → enc_r = encoded_r ∧ OnCurveRust R ∧
        edwards.EdwardsPoint.compress R = ok enc_r ∧ ValidRust s ∧
        toNatRust s = bytesToNat encoded_s := by
  obtain ⟨res, he, hc, hr, hm⟩ := decode_signature_model_spec sig
  refine ⟨res, he, hc, hr, ?_⟩
  intro enc R s h
  obtain ⟨hb, hR, henc, hs, hn, _⟩ := hm enc R s h
  exact ⟨hb, hR, henc, hs, hn⟩

/-! ### Verification equations -/

private theorem double_identity :
    ProjEq (Edwards.double Edwards.identity) Edwards.identity := by
  have hi := Edwards.identity_onCurve
  exact projEq_trans (Edwards.add_complete hi hi) (Edwards.double_eq_add_self hi)
    (Edwards.add_identity_right hi)

private theorem difference_identity {P Q : Edwards.Coords} (hp : OnCurve P)
    (hq : OnCurve Q) : ProjEq (Edwards.add P (Edwards.neg Q)) Edwards.identity ↔ ProjEq P Q := by
  have hn := Edwards.neg_onCurve hq
  have hi := Edwards.identity_onCurve
  constructor
  · intro h
    have cancel : ProjEq (Edwards.add (Edwards.neg Q) Q) Edwards.identity :=
      projEq_trans (Edwards.add_complete hq hn) Edwards.add_comm (Edwards.add_neg_right hq)
    have addBack := add_projEq_compat (Edwards.add_complete hp hn) hi hq hq h (projEq_refl Q)
    have path := projEq_trans (Edwards.add_complete hi hq) addBack (Edwards.add_identity_left hq)
    have reassociate := Edwards.add_assoc hp hn hq
    have remove := add_projEq_compat hp hp (Edwards.add_complete hn hq) hi (projEq_refl P) cancel
    exact projEq_trans (Edwards.add_complete hp hi) (projEq_symm (Edwards.add_identity_right hp))
      (projEq_trans (Edwards.add_complete hp (Edwards.add_complete hn hq)) (projEq_symm remove)
        (projEq_trans (Edwards.add_complete (Edwards.add_complete hp hn) hq)
          (projEq_symm reassociate) path))
  · intro h
    exact projEq_trans (Edwards.add_complete hq hn)
      (add_projEq_compat hp hq hn hn h (projEq_refl _)) (Edwards.add_neg_right hq)

theorem rust_ed448_verify_equation_spec (publicKey R : Point) (s k : scalar.Scalar)
    (hp : OnCurveRust publicKey) (hR : OnCurveRust R) (hs : ValidRust s) (hk : ValidRust k)
    (strict : Bool) :
    let lhs := scalarAction (toNatRust s) Edwards.basepoint
    let rhs := Edwards.add (toModelPoint R) (scalarAction (toNatRust k) (toModelPoint publicKey))
    ∃ res, ed448.verify_equation publicKey R s k strict = ok res ∧
      (res = .Ok () ↔ if strict then ProjEq lhs rhs else
        ProjEq (Edwards.double (Edwards.double (Edwards.add lhs (Edwards.neg rhs))))
          Edwards.identity) := by
  obtain ⟨N, eN, vN, lN⟩ := rust_edwards_neg_spec publicKey hp.1
  have hN := onCurveRust vN (lN ▸ Edwards.neg_onCurve hp.2)
  obtain ⟨T, eT, hT, lT⟩ := rust_edwards_vartime_double_scalar_mul_basepoint_spec k N s hN hk hs
  obtain ⟨D, eD, hDv, lD⟩ := rust_edwards_sub_spec T R hT.1 hR.1
  obtain ⟨I, eI, hI, lI⟩ := rust_edwards_identity_spec
  have hD : OnCurveRust D := ⟨hDv, lD ▸ Edwards.add_complete hT.2 (Edwards.neg_onCurve hR.2)⟩
  let lhs := scalarAction (toNatRust s) Edwards.basepoint
  let rhs := Edwards.add (toModelPoint R) (scalarAction (toNatRust k) (toModelPoint publicKey))
  let delta := Edwards.add lhs (Edwards.neg rhs)
  have hL : OnCurve lhs := scalarAction_onCurve _ Edwards.basepoint_onCurve
  have hkm := scalarAction_onCurve (toNatRust k) hp.2
  have hRt : OnCurve rhs := Edwards.add_complete hR.2 hkm
  have hDelta : OnCurve delta := Edwards.add_complete hL (Edwards.neg_onCurve hRt)
  have eqD : ProjEq (toModelPoint D) delta := by
    apply (pointClass_eq (hp := hD.2) (hq := hDelta)).mp
    have hNegScalar := scalarAction_onCurve (toNatRust k) hN.2
    have tClass := (pointClass_eq (hp := hT.2)
      (hq := Edwards.add_complete hNegScalar hL)).mpr lT
    have negClass : pointClass (toModelPoint N) hN.2 = -pointClass (toModelPoint publicKey) hp.2 :=
      (pointClass_eq_of_eq lN hN.2 (Edwards.neg_onCurve hp.2)).trans (pointClass_neg hp.2)
    have dClass : pointClass (toModelPoint D) hD.2 =
        pointClass (toModelPoint T) hT.2 - pointClass (toModelPoint R) hR.2 := by
      rw [pointClass_eq_of_eq lD hD.2 (Edwards.add_complete hT.2 (Edwards.neg_onCurve hR.2)),
        pointClass_add hT.2 (Edwards.neg_onCurve hR.2), pointClass_neg hR.2, sub_eq_add_neg]
    rw [dClass, tClass, pointClass_add hNegScalar hL, pointClass_scalarAction _ hN.2, negClass]
    change _ = pointClass (Edwards.add lhs (Edwards.neg rhs)) hDelta
    rw [pointClass_add hL (Edwards.neg_onCurve hRt), pointClass_neg hRt]
    change _ = pointClass lhs hL + -pointClass
      (Edwards.add (toModelPoint R) (scalarAction (toNatRust k) (toModelPoint publicKey))) hRt
    rw [pointClass_add hR.2 hkm, pointClass_scalarAction _ hp.2, smul_neg]
    abel
  have finish (P : Point) (hP : OnCurveRust P) {M : Edwards.Coords} (hM : OnCurve M)
      (h : ProjEq (toModelPoint P) M) :
      (ProjEq (toModelPoint P) (toModelPoint I) ↔ ProjEq M Edwards.identity) := by
    rw [lI]
    exact ⟨projEq_trans hP.2 (projEq_symm h), projEq_trans hM h⟩
  change ∃ res : core.result.Result Unit ed448.Error,
    _ ∧ (res = .Ok () ↔ if strict then ProjEq lhs rhs else
    ProjEq (Edwards.double (Edwards.double delta)) Edwards.identity)
  simp only [ed448.verify_equation, eN, eT, eD, bind_ok,
    edwards.EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub,
    Shared1EdwardsPoint.Insts.CoreOpsArithSubShared0EdwardsPointEdwardsPoint.sub]
  cases strict
  · obtain ⟨C, eC, hCv, lC⟩ := rust_edwards_mul_by_cofactor_spec D hDv
    have hC : OnCurveRust C := ⟨hCv, lC ▸ Edwards.double_complete (Edwards.double_complete hD.2)⟩
    have eqC : ProjEq (toModelPoint C) (Edwards.double (Edwards.double delta)) := by
      rw [lC]
      exact Edwards.double_projEq_compat (Edwards.double_complete hD.2) (Edwards.double_complete hDelta)
        (Edwards.double_projEq_compat hD.2 hDelta eqD)
    have eq := finish C hC (Edwards.double_complete (Edwards.double_complete hDelta)) eqC
    simp only [Bool.false_eq_true, ite_false, eC, eI, bind_ok, rust_edwards_eq_spec C I hC hI]
    by_cases h : ProjEq (toModelPoint C) (toModelPoint I)
    · exact ⟨.Ok (), by simp [h], by simp [eq.mp h]⟩
    · exact ⟨.Err .InvalidSignature, by simp [h], by simp [mt eq.mpr h]⟩
  · have eq := (finish D hD hDelta eqD).trans (difference_identity hL hRt)
    simp only [ite_true, eI, bind_ok, rust_edwards_eq_spec D I hD hI]
    by_cases h : ProjEq (toModelPoint D) (toModelPoint I)
    · exact ⟨.Ok (), by simp [h], by simp [eq.mp h]⟩
    · exact ⟨.Err .InvalidSignature, by simp [h], by simp [mt eq.mpr h]⟩

private theorem rust_compressed_point_recovers (P R : Point) (enc : Bytes57)
    (hp : OnCurveRust P) (hr : OnCurveRust R)
    (ep : edwards.EdwardsPoint.compress P = ok enc)
    (er : edwards.EdwardsPoint.compress R = ok enc) :
    CanonicalEdwardsEncoding enc ∧ ProjEq (toModelPoint R) (toModelPoint P) := by
  obtain ⟨pBytes, pCall, pModel⟩ := rust_edwards_compress_spec P hp
  obtain ⟨rBytes, rCall, rModel⟩ := rust_edwards_compress_spec R hr
  have pEnc := Result.ok_injective (pCall.symm.trans ep)
  have rEnc := Result.ok_injective (rCall.symm.trans er)
  subst pBytes
  subst rBytes
  obtain ⟨Q, hQ, pQ⟩ := Edwards.decompress_compress_roundtrip hp.2
  have decomp : Edwards.decompress (toModelBytes enc) = some Q := pModel ▸ hQ
  obtain ⟨opt, _, _, matchModel, canonical, _⟩ := rust_edwards_decompress_spec enc
  have flag : opt.flag = 1#u8 := by
    by_contra h
    simp [h, decomp] at matchModel
  refine ⟨canonical.mp flag, ?_⟩
  obtain ⟨T, hT, rT⟩ := Edwards.decompress_compress_roundtrip hr.2
  have decoded : Edwards.decompress (toModelBytes enc) = some T := rModel ▸ hT
  have eq : T = Q := Option.some.inj (decoded.symm.trans decomp)
  exact projEq_trans (Edwards.decompress_onCurve hQ) (projEq_symm (eq ▸ rT)) pQ

theorem rust_ed448_sign_verify_roundtrip (secret r k : scalar.Scalar)
    (hsecret : ValidRust secret) (hr : ValidRust r) (hk : ValidRust k) (strict : Bool) :
    ∃ vk R enc_r sig R' s',
      ed448.public_key_from_scalar secret = ok vk ∧
      edwards.EdwardsPoint.mul_base r = ok R ∧
      edwards.EdwardsPoint.compress R = ok enc_r ∧
      ed448.assemble_signature enc_r r k secret = ok sig ∧
      ed448.decode_signature sig = ok (.Ok (enc_r, R', s')) ∧
      ed448.verify_equation vk.point R' s' k strict = ok (.Ok ()) ∧
      (toNatRust secret ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) := by
  obtain ⟨vk, evk, hvk, lvk, _, hstrict⟩ := rust_ed448_public_key_from_scalar_spec secret hsecret
  obtain ⟨R, eR, hR, lR⟩ := rust_edwards_mul_base_spec r hr
  obtain ⟨enc_r, eEnc, _⟩ := rust_edwards_compress_spec R hR
  obtain ⟨sig, eSig, eqEnc, eqScalar, trailing⟩ :=
    rust_ed448_assemble_signature_spec enc_r r k secret hr hk hsecret
  have hc := (rust_compressed_point_recovers R R enc_r hR hR eEnc eEnc).1
  obtain ⟨dec, eDec, accept, _, fields⟩ := rust_ed448_decode_signature_spec sig
  obtain ⟨R', s', eDecoded⟩ := accept.mpr ⟨eqEnc.symm ▸ hc, trailing,
    eqScalar.symm ▸ Nat.mod_lt _ (by decide : 0 < q)⟩
  obtain ⟨_, hR', ec', hs', ns'⟩ := fields _ _ _ eDecoded
  rw [eqEnc] at eDecoded ec'
  have lR' := (rust_compressed_point_recovers R R' enc_r hR hR' eEnc ec').2
  refine ⟨vk, R, enc_r, sig, R', s', evk, eR, eEnc, eSig, eDec.trans (congrArg ok eDecoded), ?_, hstrict⟩
  obtain ⟨out, eOut, accept⟩ := rust_ed448_verify_equation_spec vk.point R' s' k hvk hR' hs' hk strict
  let rn := toNatRust r
  let kn := toNatRust k
  let sn := toNatRust secret
  let lhs := scalarAction (toNatRust s') Edwards.basepoint
  let Rk := scalarAction kn (toModelPoint vk.point)
  let rhs := Edwards.add (toModelPoint R') Rk
  have hb := Edwards.basepoint_onCurve
  have hRk : OnCurve Rk := scalarAction_onCurve kn hvk.2
  have hL : OnCurve lhs := scalarAction_onCurve _ hb
  have hRt : OnCurve rhs := Edwards.add_complete hR'.2 hRk
  have hNonce := scalarAction_onCurve rn hb
  have hSecret := scalarAction_onCurve sn hb
  have hProd := scalarAction_onCurve (kn * sn) hb
  have eqR := projEq_trans hR.2 lR' lR
  have eqK : ProjEq Rk (scalarAction (kn * sn) Edwards.basepoint) :=
    projEq_trans (scalarAction_onCurve kn hSecret) (scalarAction_compat kn hvk.2 hSecret lvk)
      (projEq_symm (Edwards.scalarAction_mul kn sn hb))
  have equation : ProjEq lhs rhs := by
    dsimp only [lhs]
    rw [ns', eqScalar]
    exact projEq_trans (scalarAction_onCurve (rn + kn * sn) hb) (basepoint_reduce _)
      (projEq_trans (Edwards.add_complete hNonce hProd) (Edwards.scalarAction_add rn (kn * sn) hb)
        (projEq_symm (add_projEq_compat hR'.2 hNonce hRk hProd eqR eqK)))
  apply eOut.trans
  apply congrArg ok
  apply accept.mpr
  change if strict then ProjEq lhs rhs else
    ProjEq (Edwards.double (Edwards.double (Edwards.add lhs (Edwards.neg rhs)))) Edwards.identity
  cases strict
  · have hDelta := Edwards.add_complete hL (Edwards.neg_onCurve hRt)
    have eqD := (difference_identity hL hRt).mpr equation
    have hi := Edwards.identity_onCurve
    have eqD' := projEq_trans (Edwards.double_complete hi) (Edwards.double_projEq_compat hDelta hi eqD)
      double_identity
    exact projEq_trans (Edwards.double_complete hi)
      (Edwards.double_projEq_compat (Edwards.double_complete hDelta) hi eqD') double_identity
  · exact equation


/-! ### RFC 8032 transcripts and public byte interfaces -/

open Shake256Proofs (ValidSponge toByte fromByte)

theorem rust_ed448_signing_key_from_bytes (seed : Bytes57) :
    ed448.SigningKey.from_bytes seed = ok seed := rfl

theorem rust_ed448_signing_key_to_bytes (sk : ed448.SigningKey) :
    ed448.SigningKey.to_bytes sk = ok sk := rfl

theorem rust_ed448_verifying_key_to_bytes (vk : ed448.VerifyingKey) :
    ed448.VerifyingKey.to_bytes vk = ok vk.bytes := rfl

theorem rust_ed448_signature_from_bytes (bytes : Bytes114) :
    ed448.Signature.from_bytes bytes = ok bytes := rfl

theorem rust_ed448_signature_to_bytes (sig : ed448.Signature) :
    ed448.Signature.to_bytes sig = ok sig := rfl

def domPrefix : Array U8 8#usize :=
  Array.make 8#usize [83#u8, 105#u8, 103#u8, 69#u8, 100#u8, 52#u8, 52#u8, 56#u8]

/-- RFC 8032 domain separation string for Ed448 and Ed448ph. -/
def dom4Bytes (flag : U8) (context : List U8) : List U8 :=
  domPrefix.val ++ [flag, fromByte (UInt8.ofNat context.length)] ++ context

theorem rust_ed448_dom4_unchecked_spec (flag len : U8) (ctx : Slice U8) :
    ∃ d, ed448.dom4_unchecked flag len ctx = ok d ∧
      ValidSponge d (domPrefix.val ++ [flag, len] ++ ctx.val) := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨a, ea, ha⟩ := Shake256Proofs.update_spec _ [] domPrefix.to_slice hn
  let header := Array.make 2#usize [flag, len]
  obtain ⟨b, eb, hb⟩ := Shake256Proofs.update_spec a _ header.to_slice ha
  obtain ⟨d, ed, hd⟩ := Shake256Proofs.update_spec b _ ctx hb
  refine ⟨d, ?_, ?_⟩
  · simp only [domPrefix] at ea
    simp only [header] at eb
    simp only [ed448.dom4_unchecked, en, lift, bind_ok, ea, eb, ed]
  · simpa only [List.nil_append, Array.val_to_slice, header, Array.make_val] using hd

theorem rust_ed448_dom4_spec (flag : U8) (ctx : Slice U8) :
    if ctx.val.length > 255 then ed448.dom4 flag ctx = ok (.Err .ContextTooLong)
    else ∃ d, ed448.dom4 flag ctx = ok (.Ok d) ∧ ValidSponge d (dom4Bytes flag ctx.val) := by
  have hMax : (UScalar.cast .Usize core.num.U8.MAX).val = 255 := by
    rw [U8.cast_Usize_val_eq]
    rfl
  have hLen : UScalar.cast .U8 (Slice.len ctx) = fromByte (UInt8.ofNat ctx.val.length) := by
    apply UScalar.eq_of_val_eq
    change (BitVec.setWidth 8 (Slice.len ctx).bv).toNat = ctx.val.length % 256
    rw [BitVec.toNat_setWidth, show (Slice.len ctx).bv.toNat = (Slice.len ctx).val from rfl,
      Slice.len_val]
  by_cases h : 255 < ctx.val.length
  · have h' : Slice.len ctx > UScalar.cast .Usize core.num.U8.MAX := by
      change (UScalar.cast .Usize core.num.U8.MAX).val < (Slice.len ctx).val
      simpa only [hMax, Slice.len_val] using h
    simp only [ite_eq_left h, ed448.dom4, lift, bind_ok, ite_eq_left h']
  · have h' : ¬ Slice.len ctx > UScalar.cast .Usize core.num.U8.MAX := by
      change ¬ (UScalar.cast .Usize core.num.U8.MAX).val < (Slice.len ctx).val
      simpa only [hMax, Slice.len_val] using h
    obtain ⟨d, ed, hd⟩ := rust_ed448_dom4_unchecked_spec flag (fromByte (UInt8.ofNat ctx.val.length)) ctx
    rw [ite_eq_right h]
    exact ⟨d, by simp only [ed448.dom4, lift, bind_ok, ite_eq_right h', hLen, ed], hd⟩

/-- FIPS 202 SHAKE256 output, expressed in the extracted byte type. -/
def shakeBytes (msg : List U8) (n : Nat) : List U8 :=
  (Curve448Math.Shake256.shake256 (msg.map toByte) n).map fromByte

theorem rust_ed448_prehash_spec (msg : Slice U8) :
    ∃ h, ed448.prehash msg = ok h ∧ h.val = shakeBytes msg.val 64 :=
  by
    obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
    obtain ⟨st, es, hs⟩ := Shake256Proofs.update_spec Shake256Proofs.empty [] msg hn
    obtain ⟨h, eh, hh⟩ := Shake256Proofs.finalize_into_spec 64#usize st (Array.repeat _ 0#u8) _ hs
    exact ⟨h, by simp only [ed448.prehash, en, es, eh, bind_ok, uncurry],
      by simpa only [shakeBytes, List.nil_append, show (64#usize).val = 64 from rfl] using hh⟩

/-- Interpret SHAKE256's 114 output octets as a little-endian integer. -/
def hashInteger (msg : List U8) : Nat :=
  ScalarCompleteProofs.digits 256 (fun i => (shakeBytes msg 114)[i]!.val) 114

theorem rust_ed448_challenge_spec (d : shake256.Shake256) (dom : List U8)
    (hd : ValidSponge d dom) (R A : Bytes57) (msg : Slice U8) :
    ∃ k, ed448.challenge d R A msg = ok k ∧ ValidRust k ∧
      toNatRust k = hashInteger (dom ++ R.val ++ A.val ++ msg.val) % q := by
  obtain ⟨s, es, hs⟩ := Shake256Proofs.update_spec d dom R.to_slice hd
  obtain ⟨t, et, ht⟩ := Shake256Proofs.update_spec s _ A.to_slice hs
  obtain ⟨u, eu, hu⟩ := Shake256Proofs.update_spec t _ msg ht
  obtain ⟨hash, eh, hh⟩ := Shake256Proofs.finalize_into_spec 114#usize u (Array.repeat _ 0#u8) _ hu
  obtain ⟨k, ek, hk, nk⟩ := ScalarCompleteProofs.rust_scalar_from_bytes_mod_order_114_spec hash
  refine ⟨k, by simp only [ed448.challenge, lift, es, et, eu, eh, ek, bind_ok, uncurry], hk, ?_⟩
  rw [nk]
  simpa only [hashInteger, bytesToNat, ScalarCompleteProofs.byte, shakeBytes, Array.val_to_slice,
    show (114#usize).val = 114 from rfl] using
    congrArg (fun bytes : List U8 => ScalarCompleteProofs.digits 256 (fun i => bytes[i]!.val) 114 % q) hh

/-- RFC 8032 pruning of the first 57 seed-hash bytes. -/
def pruneSeedHash (hash : List U8) : List U8 :=
  ((hash.set 0 (hash[0]! &&& 0xfc#u8)).set 55 (hash[55]! ||| 0x80#u8)).set 56 0#u8

def prunedSeed (seed : Bytes57) : Nat :=
  ScalarCompleteProofs.digits 256
    (fun i => (pruneSeedHash (shakeBytes seed.val 114))[i]!.val) 57

attribute [local irreducible] prunedSeed hashInteger shakeBytes

theorem rust_ed448_signing_key_expand_spec (seed : ed448.SigningKey) :
    ∃ s pre, ed448.SigningKey.expand seed = ok (s, pre) ∧ ValidRust s.value ∧
      toNatRust s.value = prunedSeed seed % q ∧
      pre.value.val = (shakeBytes seed.val 114).drop 57 := by
  obtain ⟨en, hn⟩ := Shake256Proofs.new_spec
  obtain ⟨st, es, hst⟩ := Shake256Proofs.update_spec _ [] seed.to_slice hn
  obtain ⟨hash, eh, hh⟩ := Shake256Proofs.finalize_into_spec 114#usize st (Array.repeat _ 0#u8) _ hst
  obtain ⟨s, pre, pruned, ep, h0, h55, h56, hrest, hv, hs, hpre⟩ :=
    rust_ed448_expand_seed_hash_spec hash
  have ehash : hash.val = shakeBytes seed.val 114 := by simpa only [Array.val_to_slice, List.nil_append, shakeBytes, show (114#usize).val = 114 from rfl] using hh
  have eq : pruned = ((hash.set 0#usize (hash[0]! &&& 0xfc#u8)).set
      55#usize (hash[55]! ||| 0x80#u8)).set 56#usize 0#u8 := by
    apply array_ext_of_reads
    intro i hi
    by_cases g0 : i = 0
    · subst i
      simpa only [h0, Array.getElem!_Nat_set_ne _ 56#usize 0 _ (by decide),
        Array.getElem!_Nat_set_ne _ 55#usize 0 _ (by decide)] using
        (read_set hash 0#usize (hash[0]! &&& 0xfc#u8) 0 rfl (by decide)).symm
    by_cases g55 : i = 55
    · subst i
      simpa only [h55, Array.getElem!_Nat_set_ne _ 56#usize 55 _ (by decide)] using
        (read_set (hash.set 0#usize (hash[0]! &&& 0xfc#u8)) 55#usize
          (hash[55]! ||| 0x80#u8) 55 rfl (by decide)).symm
    by_cases g56 : i = 56
    · subst i
      exact h56.trans (read_set _ 56#usize 0#u8 56 rfl (by decide)).symm
    rw [hrest i hi g0 g55 g56, Array.getElem!_Nat_set_ne _ 56#usize i _ (Ne.symm g56),
      Array.getElem!_Nat_set_ne _ 55#usize i _ (Ne.symm g55),
      Array.getElem!_Nat_set_ne _ 0#usize i _ (Ne.symm g0)]
  have eqPruned : pruned.val = pruneSeedHash (shakeBytes seed.val 114) := by
    rw [eq]
    simp only [Array.set_val_eq, Array.getElem!_Nat_eq, ehash, pruneSeedHash]
    rfl
  refine ⟨s, pre, ?_, hv, ?_, ?_⟩
  · simp only [ed448.SigningKey.expand, en, es, eh, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, lift, bind_ok, ep, uncurry]
  · have copy (i : Nat) (hi : i < 56) :
        ScalarCompleteProofs.byte (byteSlice 56#usize pruned 0) i = pruned.val[i]!.val := by
      have e : (byteSlice 56#usize pruned 0)[i]! = pruned[i]! := by
        simpa only [Nat.zero_add] using slice_byte (len := 56#usize) pruned 0 i hi
      exact congrArg UScalar.val ((Array.getElem!_Nat_eq _ i).symm.trans
        (e.trans (Array.getElem!_Nat_eq pruned i)))
    have all (n : Nat) (hn : n ≤ 56) :
        ScalarCompleteProofs.digits 256 (ScalarCompleteProofs.byte (byteSlice 56#usize pruned 0)) n =
        ScalarCompleteProofs.digits 256 (fun i => pruned.val[i]!.val) n := by
      induction n with
      | zero => rfl
      | succ n ih => rw [ScalarCompleteProofs.digits, ScalarCompleteProofs.digits,
          copy n (by omega), ih (by omega)]
    have hz : pruned.val[56]! = 0#u8 := (Array.getElem!_Nat_eq pruned 56).symm.trans h56
    have he : ScalarCompleteProofs.digits 256 (fun i => pruned.val[i]!.val) 57 =
        ScalarCompleteProofs.digits 256 (fun i => pruned.val[i]!.val) 56 := by
      change _ + 256^56 * pruned.val[56]!.val = _
      simp only [hz, show (0#u8).val = 0 from rfl, Nat.mul_zero, Nat.add_zero]
    have hp : bytesToNat (byteSlice 56#usize pruned 0) = prunedSeed seed := by
      unfold prunedSeed
      calc
        _ = ScalarCompleteProofs.digits 256 (fun i => pruned.val[i]!.val) 56 := all 56 (Nat.le_refl _)
        _ = ScalarCompleteProofs.digits 256 (fun i => pruned.val[i]!.val) 57 := he.symm
        _ = _ := congrArg (fun bytes : List U8 =>
          ScalarCompleteProofs.digits 256 (fun i => bytes[i]!.val) 57) eqPruned
    exact hs.trans (congrArg (· % q) hp)
  · rw [hpre, ← ehash]
    apply List.ext_getElem
    · simp
    · intro i hl hr
      have hi : i < (57#usize).val := by simpa only [Array.property] using hl
      have hi' : i < 57 := hi
      have hh : 57 + i < hash.val.length := by
        rw [Array.property, show (114#usize).val = 114 from rfl]
        omega
      calc
        (byteSlice 57#usize hash 57).val[i] = (byteSlice 57#usize hash 57).val[i]! :=
          (getElem!_pos (byteSlice 57#usize hash 57).val i hl).symm
        _ = hash[57 + i]! :=
          (Array.getElem!_Nat_eq (byteSlice 57#usize hash 57) i).symm.trans (slice_byte hash 57 i hi)
        _ = hash.val[57 + i] := (Array.getElem!_Nat_eq hash _).trans (getElem!_pos hash.val _ hh)
        _ = (hash.val.drop 57)[i] := (List.getElem_drop (xs := hash.val) (i := 57) (j := i) (h := hr)).symm

attribute [local irreducible] Edwards.scalarAction Edwards.compress

private theorem basepoint_refinement (P : Edwards.Coords) (n reduced : Nat)
    (h : ProjEq P (scalarAction reduced Edwards.basepoint)) (hn : reduced = n % q) :
    ProjEq P (scalarAction n Edwards.basepoint) := by
  subst reduced
  exact projEq_trans (scalarAction_onCurve (n % q) Edwards.basepoint_onCurve)
    h (basepoint_reduce n)

private theorem derived_key_strict (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (n : Nat) (h : ProjEq (toModelPoint vk.point) (scalarAction (n % q) Edwards.basepoint))
    (strict : n % q ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) :
    ed448.VerifyingKey.is_strict_key vk = ok true ↔ n % q ≠ 0 := by
  refine ⟨?_, strict⟩
  intro call hz
  obtain ⟨b, eb, hb⟩ := rust_ed448_is_strict_key_spec vk hv
  have nonidentity := (hb.mp (Result.ok_injective (eb.symm.trans call))).1
  apply nonidentity
  simpa only [hz, Edwards.scalarAction] using h

theorem rust_ed448_signing_key_verifying_key_spec (seed : ed448.SigningKey) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧ OnCurveRust vk.point ∧
      ProjEq (toModelPoint vk.point) (scalarAction (prunedSeed seed) Edwards.basepoint) ∧
      toModelBytes vk.bytes = Edwards.compress (scalarAction (prunedSeed seed) Edwards.basepoint) ∧
      (ed448.VerifyingKey.is_strict_key vk = ok true ↔ prunedSeed seed % q ≠ 0) := by
  obtain ⟨s, pre, es, hs, ns, _⟩ := rust_ed448_signing_key_expand_spec seed
  obtain ⟨vk, ev, hv, eq, enc, strict⟩ := rust_ed448_public_key_from_scalar_spec s.value hs
  obtain ⟨bs, ebs, hbs⟩ := rust_edwards_compress_spec vk.point hv
  have hb : bs = vk.bytes := Result.ok_injective (ebs.symm.trans enc)
  let n := prunedSeed seed
  have hp := basepoint_refinement (toModelPoint vk.point) n (toNatRust s.value) eq ns
  have hmodel : toModelBytes vk.bytes = Edwards.compress (scalarAction n Edwards.basepoint) :=
    (congrArg toModelBytes hb.symm).trans
      (hbs.trans (Edwards.compress_projEq_congr hv.2 (scalarAction_onCurve n Edwards.basepoint_onCurve) hp))
  have hReduced : ProjEq (toModelPoint vk.point) (scalarAction (n % q) Edwards.basepoint) :=
    Eq.mp (congrArg (fun v => ProjEq (toModelPoint vk.point) (scalarAction v Edwards.basepoint)) ns) eq
  have eStrict : n % q ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true :=
    fun h => strict (fun hz => h (ns.symm.trans hz))
  have eCall : ed448.SigningKey.verifying_key seed = ok vk := by
    simp only [ed448.SigningKey.verifying_key, es,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok, ev, uncurry]
  exact ⟨vk, eCall, hv, hp, hmodel, derived_key_strict vk hv n hReduced eStrict⟩

private theorem nonce_spec (d : shake256.Shake256) (dom : List U8) (hd : ValidSponge d dom)
    (pre : Bytes57) (msg : Slice U8) :
    ∃ d₁ d₂ hash r, shake256.Shake256.update d pre.to_slice = ok d₁ ∧
      shake256.Shake256.update d₁ msg = ok d₂ ∧
      shake256.Shake256.finalize_into d₂ (Array.repeat 114#usize 0#u8) = ok (Shake256Proofs.empty, hash) ∧
      scalar.Scalar.from_bytes_mod_order_114 hash = ok r ∧ ValidRust r ∧
      toNatRust r = hashInteger (dom ++ pre.val ++ msg.val) % q := by
  obtain ⟨d₁, e₁, h₁⟩ := Shake256Proofs.update_spec d dom pre.to_slice hd
  obtain ⟨d₂, e₂, h₂⟩ := Shake256Proofs.update_spec d₁ _ msg h₁
  obtain ⟨hash, eh, hh⟩ := Shake256Proofs.finalize_into_spec 114#usize d₂ (Array.repeat _ 0#u8) _ h₂
  obtain ⟨r, er, hr, nr⟩ := ScalarCompleteProofs.rust_scalar_from_bytes_mod_order_114_spec hash
  refine ⟨d₁, d₂, hash, r, e₁, e₂, eh, er, hr, ?_⟩
  rw [nr]
  simpa only [hashInteger, bytesToNat, ScalarCompleteProofs.byte, shakeBytes, Array.val_to_slice,
    show (114#usize).val = 114 from rfl] using
    congrArg (fun bytes : List U8 => ScalarCompleteProofs.digits 256 (fun i => bytes[i]!.val) 114 % q) hh

private theorem signing_scalar_mod (r k s q : Nat) :
    (r % q + k % q * (s % q)) % q = (r + k * s) % q := by
  calc
    _ = (r % q + (k % q * (s % q)) % q) % q := (Nat.add_mod_mod ..).symm
    _ = (r % q + (k * s) % q) % q := by rw [Nat.mul_mod_mod, Nat.mod_mul_mod]
    _ = _ := (Nat.add_mod ..).symm

/-- The deterministic signature bytes specified by RFC 8032. The supplied
message is already prehashed when the domain flag is set. -/
def SigningOutput (seed : Bytes57) (vk : ed448.VerifyingKey) (sig : ed448.Signature)
    (dom msg : List U8) : Prop :=
  let pre := (shakeBytes seed.val 114).drop 57
  let r := hashInteger (dom ++ pre ++ msg)
  let enc := byteSlice 57#usize sig 0
  let k := hashInteger (dom ++ enc.val ++ vk.bytes.val ++ msg)
  toModelBytes enc = Edwards.compress (scalarAction r Edwards.basepoint) ∧
    bytesToNat (byteSlice 56#usize sig 57) = (r + k * prunedSeed seed) % q ∧ sig[113]! = 0#u8

theorem rust_ed448_sign_inner_spec (seed : ed448.SigningKey) (msg : Slice U8)
    (d : shake256.Shake256) (dom : List U8) (hd : ValidSponge d dom) :
    ∃ vk sig R enc s k,
      ed448.SigningKey.verifying_key seed = ok vk ∧
      ed448.SigningKey.sign_inner seed msg d = ok sig ∧
      ed448.decode_signature sig = ok (.Ok (enc, R, s)) ∧
      ed448.challenge d enc vk.bytes msg = ok k ∧
      toNatRust k = hashInteger (dom ++ enc.val ++ vk.bytes.val ++ msg.val) % q ∧
      (∀ strict, ed448.verify_equation vk.point R s k strict = ok (.Ok ())) ∧
      (prunedSeed seed % q ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true) ∧
      SigningOutput seed vk sig dom msg.val := by
  obtain ⟨secret, pre, es, hs, ns, hp⟩ := rust_ed448_signing_key_expand_spec seed
  obtain ⟨vk, ev, _, _, _, _⟩ := rust_ed448_public_key_from_scalar_spec secret.value hs
  obtain ⟨d₁, d₂, hash, r, e₁, e₂, eh, er, hr, nr⟩ := nonce_spec d dom hd pre.value msg
  obtain ⟨T, eT, hT, mT⟩ := rust_edwards_mul_base_spec r hr
  obtain ⟨enc, ee, mE⟩ := rust_edwards_compress_spec T hT
  obtain ⟨k, ek, hk, nk⟩ := rust_ed448_challenge_spec d dom hd enc vk.bytes msg
  obtain ⟨vk', T', enc', sig, R, s, ev', eT', ee', eSig, eDec, eEq, hStrict⟩ :=
    rust_ed448_sign_verify_roundtrip secret.value r k hs hr hk false
  have hV := Result.ok_injective (ev'.symm.trans ev)
  have hT' := Result.ok_injective (eT'.symm.trans eT)
  subst vk' T'
  have hE := Result.ok_injective (ee'.symm.trans ee)
  subst enc'
  refine ⟨vk, sig, R, enc, s, k, ?_, ?_, eDec, ek, nk, ?_, by simpa only [ns] using hStrict, ?_⟩
  · simp only [ed448.SigningKey.verifying_key, es, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      bind_ok, ev, uncurry]
  · simp only [ed448.SigningKey.sign_inner, es, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      Shake256Proofs.clone_spec, lift, bind_ok, ev, e₁, e₂, eh, er, eT, ee,
      ek, eSig, uncurry]
  · intro strict
    cases strict
    · exact eEq
    · obtain ⟨v', t', enc', sig', R', s', ev', et', ee', es', ed', eq', _⟩ :=
        rust_ed448_sign_verify_roundtrip secret.value r k hs hr hk true
      have hV' := Result.ok_injective (ev'.symm.trans ev)
      have hT' := Result.ok_injective (et'.symm.trans eT)
      subst v' t'
      have hE' := Result.ok_injective (ee'.symm.trans ee)
      subst enc'
      have hSig := Result.ok_injective (es'.symm.trans eSig)
      subst sig'
      have hDec := Result.ok_injective (ed'.symm.trans eDec)
      cases hDec
      exact eq'
  · obtain ⟨out, eOut, encOut, scalarOut, zeroOut⟩ :=
      rust_ed448_assemble_signature_spec enc r k secret.value hr hk hs
    have eqOut := Result.ok_injective (eOut.symm.trans eSig)
    subst out
    rw [hp] at nr
    let n := hashInteger (dom ++ (shakeBytes seed.val 114).drop 57 ++ msg.val)
    have hT' := basepoint_refinement (toModelPoint T) n (toNatRust r) mT nr
    have hEncoding := Edwards.compress_projEq_congr hT.2 (scalarAction_onCurve n Edwards.basepoint_onCurve) hT'
    refine ⟨(congrArg toModelBytes encOut).trans (mE.trans hEncoding), ?_, zeroOut⟩
    rw [scalarOut, nr, nk, ns, encOut]
    exact signing_scalar_mod _ _ _ _

private theorem verify_inner_after_checks (vk : ed448.VerifyingKey) (msg : Slice U8)
    (sig : ed448.Signature) (d : shake256.Shake256) (strict : Bool)
    (hkey : strict = true → ed448.VerifyingKey.is_strict_key vk = ok true) :
    ed448.VerifyingKey.verify_inner vk msg sig d strict =
      (do let res ← ed448.decode_signature sig
          match res with
          | .Err err => ok (.Err err)
          | .Ok (enc, R, s) =>
            let k ← ed448.challenge d enc vk.bytes msg
            ed448.verify_equation vk.point R s k strict) := by
  cases strict
  · simp only [ed448.VerifyingKey.verify_inner, Bool.false_eq_true, ite_false]
    congr
    funext res
    rcases res with ⟨enc, R, s⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
  · simp only [ed448.VerifyingKey.verify_inner, ite_true, hkey rfl, bind_ok]
    congr
    funext res
    rcases res with ⟨enc, R, s⟩ | e <;> simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]

theorem rust_ed448_sign_inner_verify_inner (seed : ed448.SigningKey) (msg : Slice U8)
    (d : shake256.Shake256) (dom : List U8) (hd : ValidSponge d dom) :
    ∃ vk sig, ed448.SigningKey.verifying_key seed = ok vk ∧
      ed448.SigningKey.sign_inner seed msg d = ok sig ∧
      ed448.VerifyingKey.verify_inner vk msg sig d false = ok (.Ok ()) ∧
      (prunedSeed seed % q ≠ 0 →
        ed448.VerifyingKey.is_strict_key vk = ok true ∧
        ed448.VerifyingKey.verify_inner vk msg sig d true = ok (.Ok ())) ∧
      SigningOutput seed vk sig dom msg.val := by
  obtain ⟨vk, sig, R, enc, s, k, ev, es, ed, ek, _, eq, hstrict, hOutput⟩ :=
    rust_ed448_sign_inner_spec seed msg d dom hd
  refine ⟨vk, sig, ev, es, ?_, ?_, hOutput⟩
  · have h : false = true → ed448.VerifyingKey.is_strict_key vk = ok true := by simp
    simp only [verify_inner_after_checks vk msg sig d false h, ed, bind_ok, ek, eq false]
  · intro h
    refine ⟨hstrict h, ?_⟩
    simp only [verify_inner_after_checks vk msg sig d true (fun _ => hstrict h), ed, bind_ok, ek, eq true]


/-- Strict verification requires a nonidentity point killed by the subgroup order. -/
def StrictKey (vk : ed448.VerifyingKey) : Prop :=
  ¬ ProjEq (toModelPoint vk.point) Edwards.identity ∧
  ProjEq (scalarAction q (toModelPoint vk.point)) Edwards.identity

/-- Canonical signature decoding and the verification equation, with the
SHAKE256 challenge reduced modulo the prime subgroup order. -/
def SignatureEquation (vk : ed448.VerifyingKey) (sig : ed448.Signature)
    (dom msg : List U8) (strict : Bool) : Prop :=
  let enc := byteSlice 57#usize sig 0
  let s := bytesToNat (byteSlice 56#usize sig 57)
  let k := hashInteger (dom ++ enc.val ++ vk.bytes.val ++ msg) % q
  sig[113]! = 0#u8 ∧ s < q ∧
    ∃ R, Edwards.decompress (toModelBytes enc) = some R ∧
      let lhs := scalarAction s Edwards.basepoint
      let rhs := Edwards.add R (scalarAction k (toModelPoint vk.point))
      if strict then ProjEq lhs rhs else
        ProjEq (Edwards.double (Edwards.double (Edwards.add lhs (Edwards.neg rhs)))) Edwards.identity

private theorem encoded_point_is_canonical {enc : Bytes57} {R : Edwards.Coords}
    (h : Edwards.decompress (toModelBytes enc) = some R) :
    CanonicalEdwardsEncoding enc := by
  obtain ⟨opt, _, _, hm, hc, _⟩ := rust_edwards_decompress_spec enc
  apply hc.mp
  by_contra hn
  simp [hn, h] at hm

theorem rust_ed448_verify_inner_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (msg : Slice U8) (sig : ed448.Signature) (d : shake256.Shake256) (dom : List U8)
    (hd : ValidSponge d dom) (strict : Bool) :
    ∃ res, ed448.VerifyingKey.verify_inner vk msg sig d strict = ok res ∧
      (res = .Ok () ↔ (strict = true → StrictKey vk) ∧ SignatureEquation vk sig dom msg.val strict) := by
  obtain ⟨b, eb, hb⟩ := rust_ed448_is_strict_key_spec vk hv
  by_cases hkey : strict = true → b = true
  · have ekey : strict = true → ed448.VerifyingKey.is_strict_key vk = ok true :=
      fun h => eb.trans (congrArg ok (hkey h))
    have hstrict : strict = true → StrictKey vk := fun h => hb.mp (hkey h)
    have eval := verify_inner_after_checks vk msg sig d strict ekey
    obtain ⟨decoded, ed, accepts, _, data⟩ := decode_signature_model_spec sig
    cases decoded with
    | Err e =>
      refine ⟨.Err e, by simp only [eval, ed, bind_ok], ⟨by simp, ?_⟩⟩
      rintro ⟨_, hlast, hs, R, hR, _⟩
      obtain ⟨_, _, he⟩ := accepts.mpr ⟨encoded_point_is_canonical hR, hlast, hs⟩
      cases he
    | Ok decoded =>
      obtain ⟨enc, R, s⟩ := decoded
      obtain ⟨he, hR, _, hs, ns, hm⟩ := data enc R s rfl
      subst enc
      obtain ⟨_, hlast, hscalar⟩ := accepts.mp ⟨R, s, rfl⟩
      obtain ⟨k, ek, hk, nk⟩ := rust_ed448_challenge_spec d dom hd (byteSlice 57#usize sig 0) vk.bytes msg
      obtain ⟨res, er, he⟩ := rust_ed448_verify_equation_spec vk.point R s k hv hR hs hk strict
      refine ⟨res, by simp only [eval, ed, bind_ok, ek, er], ?_⟩
      rw [he, nk, ns, and_iff_right hstrict]
      constructor
      · exact fun h => ⟨hlast, hscalar, toModelPoint R, hm, h⟩
      · rintro ⟨_, _, R', hR', h⟩
        cases Option.some.inj (hm.symm.trans hR')
        exact h
  · have e : strict = true := by cases strict <;> simp_all
    subst strict
    have hfalse : b = false := by cases b <;> simp_all
    have hn : ¬ StrictKey vk := fun h => hkey (fun _ => hb.mpr h)
    exact ⟨.Err .InvalidPublicKey, by
      simp only [ed448.VerifyingKey.verify_inner, ite_true, eb, hfalse, bind_ok,
        Bool.false_eq_true, ite_false], by simp [hn]⟩

private def emptyContext : Slice U8 := (Std.Array.empty U8).to_slice

private theorem emptyContext_eq : emptyContext = (Std.Array.empty U8).to_slice := rfl

private theorem plain_dom :
    ∃ d, ed448.dom4_unchecked 0#u8 0#u8 emptyContext = ok d ∧
      ValidSponge d (dom4Bytes 0#u8 []) := by
  obtain ⟨d, ed, hd⟩ := rust_ed448_dom4_unchecked_spec 0#u8 0#u8 emptyContext
  have he : emptyContext.val = [] := (Array.val_to_slice (Std.Array.empty U8)).trans rfl
  have hz : fromByte (UInt8.ofNat 0) = 0#u8 := rfl
  exact ⟨d, ed, by simpa only [he, dom4Bytes, List.length_nil, hz] using hd⟩

theorem rust_ed448_sign_verify_completeness (seed : Bytes57) (msg : Slice U8) :
    ∃ sk vk sig, ed448.SigningKey.from_bytes seed = ok sk ∧
      ed448.SigningKey.verifying_key sk = ok vk ∧ ed448.SigningKey.sign sk msg = ok sig ∧
      ed448.VerifyingKey.verify vk msg sig = ok (.Ok ()) ∧
      (prunedSeed seed % q ≠ 0 → ed448.VerifyingKey.is_strict_key vk = ok true ∧
        ed448.VerifyingKey.verify_strict vk msg sig = ok (.Ok ())) ∧
      SigningOutput seed vk sig (dom4Bytes 0#u8 []) msg.val := by
  obtain ⟨d, ed, hd⟩ := plain_dom
  obtain ⟨vk, sig, ev, es, er, hstrict, hOutput⟩ := rust_ed448_sign_inner_verify_inner seed msg d _ hd
  refine ⟨seed, vk, sig, rfl, ev, ?_, ?_, ?_, hOutput⟩
  · simp only [ed448.SigningKey.sign, lift, bind_ok, ← emptyContext_eq, ed, es]
  · simp only [ed448.VerifyingKey.verify, lift, bind_ok, ← emptyContext_eq, ed, er]
  · intro h
    exact ⟨(hstrict h).1, by simp only [ed448.VerifyingKey.verify_strict, lift,
      bind_ok, ← emptyContext_eq, ed, (hstrict h).2]⟩

private theorem dom4_ok (flag : U8) (ctx : Slice U8) (h : ctx.val.length ≤ 255) :
    ∃ d, ed448.dom4 flag ctx = ok (.Ok d) ∧ ValidSponge d (dom4Bytes flag ctx.val) := by
  simpa only [ite_eq_right (Nat.not_lt_of_ge h)] using rust_ed448_dom4_spec flag ctx

private theorem dom4_err (flag : U8) (ctx : Slice U8) (h : ctx.val.length > 255) :
    ed448.dom4 flag ctx = ok (.Err .ContextTooLong) := by
  simpa only [ite_eq_left h] using rust_ed448_dom4_spec flag ctx

local macro "public_call" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp only [$ds,*, lift, bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from] <;> try exact bind_ok ..)

theorem rust_ed448_sign_with_context_verify_completeness
    (seed : Bytes57) (msg ctx : Slice U8) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧
      (if ctx.val.length > 255 then
        ed448.SigningKey.sign_with_context seed msg ctx = ok (.Err .ContextTooLong) ∧
        ∀ sig, ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Err .ContextTooLong)
      else ∃ sig, ed448.SigningKey.sign_with_context seed msg ctx = ok (.Ok sig) ∧
        ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Ok ()) ∧
        SigningOutput seed vk sig (dom4Bytes 0#u8 ctx.val) msg.val) := by
  by_cases h : ctx.val.length > 255
  · obtain ⟨vk, ev, _⟩ := rust_ed448_signing_key_verifying_key_spec seed
    refine ⟨vk, ev, ?_⟩
    rw [ite_eq_left h]
    have ed := dom4_err 0#u8 ctx h
    exact ⟨by public_call [ed448.SigningKey.sign_with_context, ed],
      fun sig => by public_call [ed448.VerifyingKey.verify_with_context, ed]⟩
  · obtain ⟨d, ed, hd⟩ := dom4_ok 0#u8 ctx (Nat.le_of_not_lt h)
    obtain ⟨vk, sig, ev, es, er, _, hOutput⟩ := rust_ed448_sign_inner_verify_inner seed msg d _ hd
    refine ⟨vk, ev, ?_⟩
    rw [ite_eq_right h]
    exact ⟨sig, by public_call [ed448.SigningKey.sign_with_context, ed, es],
      by public_call [ed448.VerifyingKey.verify_with_context, ed, er], hOutput⟩

theorem rust_ed448_sign_prehashed_verify_prehashed_completeness
    (seed : Bytes57) (msg ctx : Slice U8) :
    ∃ vk, ed448.SigningKey.verifying_key seed = ok vk ∧
      (if ctx.val.length > 255 then
        ed448.SigningKey.sign_prehashed seed msg ctx = ok (.Err .ContextTooLong) ∧
        ∀ sig, ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Err .ContextTooLong)
      else ∃ sig, ed448.SigningKey.sign_prehashed seed msg ctx = ok (.Ok sig) ∧
        ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Ok ()) ∧
        SigningOutput seed vk sig (dom4Bytes 1#u8 ctx.val) (shakeBytes msg.val 64)) := by
  by_cases h : ctx.val.length > 255
  · obtain ⟨vk, ev, _⟩ := rust_ed448_signing_key_verifying_key_spec seed
    refine ⟨vk, ev, ?_⟩
    rw [ite_eq_left h]
    have ed := dom4_err 1#u8 ctx h
    exact ⟨by public_call [ed448.SigningKey.sign_prehashed, ed],
      fun sig => by public_call [ed448.VerifyingKey.verify_prehashed, ed]⟩
  · obtain ⟨d, ed, hd⟩ := dom4_ok 1#u8 ctx (Nat.le_of_not_lt h)
    obtain ⟨hash, eh, hh⟩ := rust_ed448_prehash_spec msg
    obtain ⟨vk, sig, ev, es, er, _, hOutput⟩ := rust_ed448_sign_inner_verify_inner seed hash.to_slice d _ hd
    refine ⟨vk, ev, ?_⟩
    rw [ite_eq_right h]
    exact ⟨sig, by public_call [ed448.SigningKey.sign_prehashed, ed, eh, es],
      by public_call [ed448.VerifyingKey.verify_prehashed, ed, eh, er],
      by simpa only [Array.val_to_slice, hh] using hOutput⟩

theorem rust_ed448_verify_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (msg : Slice U8) (sig : ed448.Signature) :
    ∃ res, ed448.VerifyingKey.verify vk msg sig = ok res ∧
      (res = .Ok () ↔ SignatureEquation vk sig (dom4Bytes 0#u8 []) msg.val false) := by
  obtain ⟨d, ed, hd⟩ := plain_dom
  obtain ⟨res, er, hr⟩ := rust_ed448_verify_inner_spec vk hv msg sig d _ hd false
  exact ⟨res, by public_call [ed448.VerifyingKey.verify, ← emptyContext_eq, ed, er], by simpa using hr⟩

theorem rust_ed448_verify_strict_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (msg : Slice U8) (sig : ed448.Signature) :
    ∃ res, ed448.VerifyingKey.verify_strict vk msg sig = ok res ∧
      (res = .Ok () ↔ StrictKey vk ∧ SignatureEquation vk sig (dom4Bytes 0#u8 []) msg.val true) := by
  obtain ⟨d, ed, hd⟩ := plain_dom
  obtain ⟨res, er, hr⟩ := rust_ed448_verify_inner_spec vk hv msg sig d _ hd true
  exact ⟨res, by public_call [ed448.VerifyingKey.verify_strict, ← emptyContext_eq, ed, er], by simpa using hr⟩

theorem rust_ed448_verify_with_context_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (msg ctx : Slice U8) (sig : ed448.Signature) :
    if ctx.val.length > 255 then
      ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok (.Err .ContextTooLong)
    else ∃ res, ed448.VerifyingKey.verify_with_context vk msg ctx sig = ok res ∧
      (res = .Ok () ↔ SignatureEquation vk sig (dom4Bytes 0#u8 ctx.val) msg.val false) := by
  by_cases h : ctx.val.length > 255
  · public_call [ite_eq_left h, ed448.VerifyingKey.verify_with_context, dom4_err 0#u8 ctx h]
  · rw [ite_eq_right h]
    obtain ⟨d, ed, hd⟩ := dom4_ok 0#u8 ctx (Nat.le_of_not_lt h)
    obtain ⟨res, er, hr⟩ := rust_ed448_verify_inner_spec vk hv msg sig d _ hd false
    exact ⟨res, by public_call [ed448.VerifyingKey.verify_with_context, ed, er], by simpa using hr⟩

theorem rust_ed448_verify_prehashed_spec (vk : ed448.VerifyingKey) (hv : OnCurveRust vk.point)
    (msg ctx : Slice U8) (sig : ed448.Signature) :
    if ctx.val.length > 255 then
      ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok (.Err .ContextTooLong)
    else ∃ res, ed448.VerifyingKey.verify_prehashed vk msg ctx sig = ok res ∧
      (res = .Ok () ↔ SignatureEquation vk sig (dom4Bytes 1#u8 ctx.val) (shakeBytes msg.val 64) false) := by
  by_cases h : ctx.val.length > 255
  · public_call [ite_eq_left h, ed448.VerifyingKey.verify_prehashed, dom4_err 1#u8 ctx h]
  · rw [ite_eq_right h]
    obtain ⟨d, ed, hd⟩ := dom4_ok 1#u8 ctx (Nat.le_of_not_lt h)
    obtain ⟨hash, eh, hh⟩ := rust_ed448_prehash_spec msg
    obtain ⟨res, er, hr⟩ := rust_ed448_verify_inner_spec vk hv hash.to_slice sig d _ hd false
    exact ⟨res, by public_call [ed448.VerifyingKey.verify_prehashed, ed, eh, er],
      by simpa only [Bool.false_eq_true, false_implies, true_and, Array.val_to_slice, hh] using hr⟩

end Curve448Core.Ed448Proofs
