import Curve448Core.FieldCompleteProofs
import Curve448Math.Montgomery

/-! Refinement of the MIR extracted from `montgomery.rs`. -/

open Aeneas Aeneas.Std Result ControlFlow
open Curve448Math (p)
open Curve448Math.PrimeP (F residue)
open curve448 curve448.field

namespace Curve448Core.MontgomeryProofs

open Curve448Core.FieldProofs Curve448Core.FieldCompleteProofs
open Curve448Math.Montgomery (MPoint mU mMul clamp448 ladderStep LadderState ladderRound
  ladderRounds finishLadder invF x448 x448_spec)

export FieldProofs (toByteVector vector_byte)

set_option exponentiation.threshold 512

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem rust_ladder_step_spec (x1 x2 z2 x3 z3 : FieldElement)
    (hx1 : ValidRust x1) (hx2 : ValidRust x2) (hz2 : ValidRust z2)
    (hx3 : ValidRust x3) (hz3 : ValidRust z3) :
    ∃ r, montgomery.ladder_step x1 x2 z2 x3 z3 = ok r ∧
      ValidRust r.1 ∧ ValidRust r.2.1 ∧ ValidRust r.2.2.1 ∧ ValidRust r.2.2.2 ∧
      (toField r.1, toField r.2.1, toField r.2.2.1, toField r.2.2.2) =
        ladderStep (toField x1) (toField x2) (toField z2) (toField x3) (toField z3) := by
  obtain ⟨a, ea, ha, la⟩ := rust_add_spec x2 z2 hx2 hz2
  obtain ⟨aa, eaa, haa, laa⟩ := rust_square_spec a ha
  obtain ⟨b, eb, hb, lb⟩ := rust_sub_spec x2 z2 hx2 hz2
  obtain ⟨bb, ebb, hbb, lbb⟩ := rust_square_spec b hb
  obtain ⟨e, ee, he, le⟩ := rust_sub_spec aa bb haa hbb
  obtain ⟨c, ec, hc, lc⟩ := rust_add_spec x3 z3 hx3 hz3
  obtain ⟨d, ed, hd, ld⟩ := rust_sub_spec x3 z3 hx3 hz3
  obtain ⟨da, eda, hda, lda⟩ := rust_mul_spec d a hd ha
  obtain ⟨cb, ecb, hcb, lcb⟩ := rust_mul_spec c b hc hb
  obtain ⟨sum, esum, hsum, lsum⟩ := rust_add_spec da cb hda hcb
  obtain ⟨x3', ex3', hx3', lx3'⟩ := rust_square_spec sum hsum
  obtain ⟨diff, ediff, hdiff, ldiff⟩ := rust_sub_spec da cb hda hcb
  obtain ⟨ds, eds, hds, lds⟩ := rust_square_spec diff hdiff
  obtain ⟨z3', ez3', hz3', lz3'⟩ := rust_mul_spec x1 ds hx1 hds
  obtain ⟨x2', ex2', hx2', lx2'⟩ := rust_mul_spec aa bb haa hbb
  obtain ⟨a24e, ea24e, ha24e, la24e⟩ := rust_mul_small_spec e he 39081#u32
  obtain ⟨total, etotal, htotal, ltotal⟩ := rust_add_spec aa a24e haa ha24e
  obtain ⟨z2', ez2', hz2', lz2'⟩ := rust_mul_spec e total he htotal
  refine ⟨(x2', z2', x3', z3'), ?_, hx2', hz2', hx3', hz3', ?_⟩
  · simp only [montgomery.ladder_step, rust_add_ref_trait, rust_sub_ref_trait, rust_mul_ref_trait,
      rust_add_trait, rust_sub_trait, rust_mul_trait, ea, eaa, eb, ebb, ee, ec, ed, eda, ecb,
      esum, ex3', ediff, eds, ez3', ex2', ea24e, etotal, ez2', bind_ok]
  · have a24 (x : F) : x * residue (39081#u32).val = 39081*x :=
      Lean.Grind.CommSemiring.mul_comm x 39081
    simp only [ladderStep, lx2', lz2', lx3', lz3', ltotal, la24e, a24, lds, ldiff, lsum,
      lda, lcb, le, laa, lbb, la, lb, lc, ld]

def clampArray (a : Array U8 56#usize) : Array U8 56#usize :=
  let low := a.set 0#usize (a[0]! &&& 252#u8)
  low.set 55#usize (low[55]! ||| 128#u8)

private theorem bytes_split (a : Array U8 56#usize) :
    bytesToNat a =
      a[0]!.val + 256 * leDigits 256 54 (fun i => a[i+1]!.val) + 2^440 * a[55]!.val := by
  change a[0]!.val + 256 * leDigits 256 (54+1) (fun i => a[i+1]!.val) = _
  rw [leDigits_append 256 54 1]
  change a[0]!.val + 256 * (leDigits 256 54 (fun i => a[i+1]!.val) +
    256^54 * (a[55]!.val + 256*0)) = _
  rw [Nat.mul_zero, Nat.add_zero, Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  rfl

private theorem clamp_byte_values (x : Fin 256) :
    x.val &&& 252 = 4*(x.val/4) ∧ x.val ||| 128 = 128 + x.val % 128 := by
  exact (show ∀ x : Fin 256,
    x.val &&& 252 = 4*(x.val/4) ∧ x.val ||| 128 = 128 + x.val % 128 by decide +kernel) x

theorem clamp_array (a : Array U8 56#usize) :
    bytesToNat (clampArray a) = clamp448 (bytesToNat a) := by
  have interior : ∀ i < 54, (clampArray a)[i+1]!.val = a[i+1]!.val := by
    intro i hi
    unfold clampArray
    rw [Array.getElem!_Nat_set_ne _ 55#usize (i+1) _ (by change 55 ≠ i+1; omega),
      Array.getElem!_Nat_set_ne _ 0#usize (i+1) _ (by change 0 ≠ i+1; omega)]
  have low : (clampArray a)[0]!.val = 4*(a[0]!.val/4) := by
    unfold clampArray
    rw [Array.getElem!_Nat_set_ne _ 55#usize 0 _ (by decide), read_set _ 0#usize _ 0 rfl (by decide)]
    exact (clamp_byte_values ⟨a[0]!.val,a[0]!.bv.isLt⟩).1
  have high : (clampArray a)[55]!.val = 128 + a[55]!.val % 128 := by
    unfold clampArray
    rw [read_set _ 55#usize _ 55 rfl (by decide), Array.getElem!_Nat_set_ne _ 0#usize 55 _ (by decide)]
    exact (clamp_byte_values ⟨a[55]!.val,a[55]!.bv.isLt⟩).2
  rw [bytes_split (clampArray a), leDigits_congr 256 54 interior, low, high, bytes_split a]
  have hm := leDigits_lt 256 54 (fun i => a[i+1]!.val) (by decide) (fun i _ => a[i+1]!.bv.isLt)
  have h0 : a[0]!.val < 256 := a[0]!.bv.isLt
  unfold clamp448
  simp only [Nat.reducePow, Nat.mul_add, Nat.reduceMul] at *
  omega

private theorem scalar_bit (k : Array U8 56#usize) (t : Nat) (ht : t < 448) :
    (bytesToNat k).testBit t = k[t/8]!.val.testBit (t%8) := by
  let j := t/8
  let rem := t%8
  let read := fun i : Nat => k[i]!.val
  have hj : j < 56 := by dsimp [j]; omega
  have rem_lt : rem < 8 := Nat.mod_lt _ (by decide)
  have exponent : t = rem + 8*j := by dsimp [rem,j]; omega
  have prefix_lt := leDigits_lt 256 j read (by decide) (fun i _ => k[i]!.bv.isLt)
  have split : bytesToNat k = leDigits 256 j read +
      256^j * leDigits 256 (56-j) (fun i => read (j+i)) := by
    exact (congrArg (fun n => leDigits 256 n read) (show 56 = j+(56-j) by omega)).trans
      (leDigits_append 256 j (56-j) read)
  have get : (bytesToNat k / 2^(8*j)) % 256 = k[j]!.val := by
    rw [Nat.pow_mul, show 2^8 = 256 by decide, split,
      Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < 256)),
      Nat.div_eq_of_lt prefix_lt, Nat.zero_add, show 56-j = (55-j)+1 by omega, leDigits,
      Nat.add_mul_mod_self_left, Nat.add_zero, Nat.mod_eq_of_lt (show k[j]!.val < 256 from k[j]!.bv.isLt)]
  calc
    (bytesToNat k).testBit t = (bytesToNat k / 2^(8*j)).testBit rem := by rw [Nat.testBit_div_two_pow, ← exponent]
    _ = ((bytesToNat k / 2^(8*j)) % 256).testBit rem := by
      rw [show 256 = 2^8 by decide, Nat.testBit_mod_two_pow, decide_eq_true rem_lt, Bool.true_and]
    _ = _ := by rw [get]

private def choiceOf (bit : Bool) : U8 := if bit then 1#u8 else 0#u8

private theorem xor_choice (a b : Bool) :
    choiceOf a ^^^ choiceOf b = choiceOf (a != b) := by cases a <;> cases b <;> rfl

private theorem swap_choice (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) (c : Bool) :
    subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable a b (choiceOf c) =
      ok (if c then (b, a) else (a, b)) := by
  obtain ⟨r, er, _, _, h0, h1⟩ := rust_conditional_swap_spec a b (choiceOf c) ha hb
  cases c
  · exact er.trans (congrArg ok (h0 rfl))
  · exact er.trans (congrArg ok (h1 rfl))

private theorem bit_choice (k : Array U8 56#usize) (t : Usize) (ht : t.val < 448) :
    ∃ shifted, k[t.val / 8]! >>> (Usize.ofNat (t.val % 8) (by
        exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))) =
        ok shifted ∧
      (shifted &&& 1#u8) = choiceOf ((bytesToNat k).testBit t.val) := by
  let sh := Usize.ofNat (t.val % 8) (by
    exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))
  have hsh : sh.val < 8 := Nat.mod_lt _ (by decide)
  let byte := k[t.val/8]!
  let shifted : U8 := ⟨byte.bv >>> sh.val⟩
  have es : byte >>> sh = ok shifted := by
    change UScalar.shiftRight byte sh.val = _
    simp only [UScalar.shiftRight, show sh.val < UScalarTy.U8.numBits from hsh, ite_true]
    rfl
  refine ⟨shifted, es, ?_⟩
  apply UScalar.eq_of_val_eq
  rw [scalar_bit k _ ht, choiceOf, Nat.testBit_eq_decide_div_mod_eq]
  change (shifted.val &&& 1) = (if decide (byte.val / 2^sh.val % 2 = 1) then 1#u8 else 0#u8).val
  rw [Nat.and_one_is_mod, show shifted.val = byte.val / 2^sh.val from shifted_val byte sh.val]
  by_cases h : byte.val / 2^sh.val % 2 = 1
  · simp only [h, decide_true, ite_true]
    rfl
  · simp only [Nat.mod_two_ne_one.mp h]
    rfl

private abbrev Coordinates := FieldElement × FieldElement × FieldElement × FieldElement

private def validCoordinates (s : Coordinates) : Prop :=
  ValidRust s.1 ∧ ValidRust s.2.1 ∧ ValidRust s.2.2.1 ∧ ValidRust s.2.2.2

private def modelState (s : Coordinates) (b : Bool) : LadderState :=
  ⟨toField s.1, toField s.2.1, toField s.2.2.1, toField s.2.2.2, b⟩

private theorem rust_ladder_loop (k : Array U8 56#usize) (x1 : FieldElement) (hx1 : ValidRust x1)
    (remaining : Nat) (t : Usize) (ht : remaining ≤ 448) (he : t.val = remaining)
    (s : Coordinates) (hs : validCoordinates s) (b : Bool) :
    ∃ r : Coordinates, ∃ bit : Bool,
      montgomery.x448_loop k x1 s.1 s.2.1 s.2.2.1 s.2.2.2 (choiceOf b) t =
        ok (r.1, r.2.1, r.2.2.1, r.2.2.2, choiceOf bit) ∧
      validCoordinates r ∧
      modelState r bit = ladderRounds (bytesToNat k) (toField x1) remaining (modelState s b) := by
  induction remaining generalizing t s b with
  | zero =>
    have hz : t = 0#usize := UScalar.eq_of_val_eq he
    refine ⟨s, b, ?_, hs, rfl⟩
    unfold montgomery.x448_loop
    apply loop_last
    simp only [montgomery.x448_loop.body, hz, bne_self_eq_false, Bool.false_eq_true, ite_false]
  | succ n ih =>
    have ht0 : t ≠ 0#usize := fun h => Nat.noConfusion (he.symm.trans (congrArg UScalar.val h))
    let j : Usize := UScalar.ofNatCore (t.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) t.bv.isLt)
    have jv : j.val = n := by change t.val - 1 = n; omega
    have et : t - 1#usize = ok j := sub_ok t 1#usize (by change 1 ≤ t.val; omega)
    have hj : j.val < 448 := by omega
    let idx := Usize.ofNat (j.val / 8) (by exact Nat.le_trans (by omega : j.val / 8 ≤ 56) (by decide))
    let rem := Usize.ofNat (j.val % 8) (by
      exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < 8))) (by decide))
    have idxv : idx.val = j.val / 8 := rfl
    have ediv : j / 8#usize = ok idx := by
      change ok (⟨j.bv.udiv (8#usize).bv⟩ : Usize) = ok idx
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      exact BitVec.toNat_udiv
    have erem : j % 8#usize = ok rem := by
      change ok (⟨j.bv.umod (8#usize).bv⟩ : Usize) = ok rem
      apply congrArg ok
      apply UScalar.eq_of_val_eq
      exact BitVec.toNat_umod
    obtain ⟨shifted, es, bs⟩ := bit_choice k j hj
    let bit := (bytesToNat k).testBit j.val
    let sw := b != bit
    let sx := if sw then (s.2.2.1, s.1) else (s.1, s.2.2.1)
    let sz := if sw then (s.2.2.2, s.2.1) else (s.2.1, s.2.2.2)
    have ex : subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf sw) = ok sx :=
      swap_choice s.1 s.2.2.1 hs.1 hs.2.2.1 sw
    have ez : subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf sw) = ok sz :=
      swap_choice s.2.1 s.2.2.2 hs.2.1 hs.2.2.2 sw
    have vs : ValidRust sx.1 ∧ ValidRust sz.1 ∧ ValidRust sx.2 ∧ ValidRust sz.2 := by
      cases h : sw
      · simpa only [sx, sz, h, Bool.false_eq_true, ite_false, validCoordinates] using hs
      · exact (by simpa only [sx, sz, h, ite_true] using
          (show ValidRust s.2.2.1 ∧ ValidRust s.2.2.2 ∧ ValidRust s.1 ∧ ValidRust s.2.1 from
          ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩))
    obtain ⟨s', e', h2, hz2, h3, hz3, limbs⟩ :=
      rust_ladder_step_spec x1 sx.1 sz.1 sx.2 sz.2 hx1 vs.1 vs.2.1 vs.2.2.1 vs.2.2.2
    obtain ⟨r, rb, er, vr, mr⟩ := ih j (by omega) jv s' ⟨h2, hz2, h3, hz3⟩ bit
    have swap_model :
        modelState s' bit = ladderRound (toField x1) (modelState s b) bit := by
      unfold ladderRound
      have h := congrArg
        (fun r : F × F × F × F =>
          (⟨r.1, r.2.1, r.2.2.1, r.2.2.2, bit⟩ : LadderState)) limbs
      cases e : b != bit <;> simpa only [modelState, LadderState.cswap,
        sx, sz, sw, e, Bool.false_eq_true, ite_false, ite_true] using h
    refine ⟨r, rb, ?_, vr, ?_⟩
    · unfold montgomery.x448_loop at er ⊢
      apply loop_next (y := (s'.1, s'.2.1, s'.2.2.1, s'.2.2.2, choiceOf bit, j)) _ er
      have hread : idx.val < 56 := by omega
      have hs' : k[idx.val]! >>> rem = ok shifted := by simpa only [idxv, rem] using es
      have bs' : (shifted &&& 1#u8) = choiceOf bit := bs
      have xor : choiceOf b ^^^ choiceOf bit = choiceOf sw := xor_choice b bit
      have cond : (t != 0#usize) = true := bne_iff_ne.mpr ht0
      simp only [montgomery.x448_loop.body, ite_eq_left cond, et, ediv, index_ok k idx hread,
        erem, hs', lift, bind_ok, bs', xor, subtle.Choice.Insts.CoreConvertFromU8.from, ex, ez]
      change Std.bind (montgomery.ladder_step x1 sx.1 sz.1 sx.2 sz.2)
        (fun next => ok (cont (next.1, next.2.1, next.2.2.1, next.2.2.2, choiceOf bit, j))) = _
      rw [e', bind_ok]
    · have bit_eq : bit = (bytesToNat k).testBit n := congrArg (bytesToNat k).testBit jv
      rw [ladderRounds, ← bit_eq, ← swap_model]
      exact mr

private theorem zeroize_succeeds (a : Array U8 56#usize) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize
        (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) a = ok b :=
  Array.Insts.ZeroizeZeroize.zeroize_succeeds _ (fun _ => ⟨0#u8, rfl⟩) a

theorem rust_x448_spec (scalar u : Array U8 56#usize) :
    ∃ out, montgomery.x448 scalar u = ok out ∧
      bytesToNat out = x448 (bytesToNat scalar) (bytesToNat u) ∧
      bytesToNat out < p := by
  let k := clampArray scalar
  obtain ⟨x1, ex1, hx1, lx1⟩ := rust_from_bytes_mod_p_spec u
  obtain ⟨one, eone, hone, lone⟩ := rust_one_spec
  obtain ⟨s, b, erun, hs, mrun⟩ :=
    rust_ladder_loop k x1 hx1 448 448#usize (by decide) rfl (one, FieldElement.ZERO, x1, one)
      ⟨hone, rust_zero_valid, hx1, hone⟩ false
  have eladder : montgomery.x448_loop k x1 one FieldElement.ZERO x1 one 0#u8 448#usize =
      ok (s.1, s.2.1, s.2.2.1, s.2.2.2, choiceOf b) := erun
  obtain ⟨clean, eclean⟩ := zeroize_succeeds k
  let sx := if b then (s.2.2.1, s.1) else (s.1, s.2.2.1)
  let sz := if b then (s.2.2.2, s.2.1) else (s.2.1, s.2.2.2)
  have ex : subtle.ConditionallySelectable.conditional_swap.default
      FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 (choiceOf b) = ok sx :=
    swap_choice s.1 s.2.2.1 hs.1 hs.2.2.1 b
  have ez : subtle.ConditionallySelectable.conditional_swap.default
      FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 (choiceOf b) = ok sz :=
    swap_choice s.2.1 s.2.2.2 hs.2.1 hs.2.2.2 b
  have hx : ValidRust sx.1 := by
    cases b
    · exact hs.1
    · exact hs.2.2.1
  have hz : ValidRust sz.1 := by
    cases b
    · exact hs.2.1
    · exact hs.2.2.2
  obtain ⟨inv, ei, hi, li, _, _⟩ := rust_invert_spec sz.1 hz
  obtain ⟨final, ef, hf, lf⟩ := rust_mul_spec sx.1 inv hx hi
  obtain ⟨out, eo, lo⟩ := rust_to_bytes_spec final hf
  have xz :
      (modelState s b).cswap (modelState s b).swap =
        ⟨toField sx.1, toField sz.1, toField sx.2, toField sz.2, b⟩ := by
    cases b <;> rfl
  have model : bytesToNat out = x448 (bytesToNat scalar) (bytesToNat u) := by
    rw [lo, lf, li]
    have lx1' : toField x1 = residue (bytesToNat u) := congrArg residue lx1
    have state : modelState s b =
        ladderRounds (clamp448 (bytesToNat scalar)) (residue (bytesToNat u)) 448
          ⟨1, 0, residue (bytesToNat u), 1, false⟩ := by
      simpa only [k, clamp_array, modelState, lone, rust_zero_field, lx1'] using mrun
    unfold x448 finishLadder invF
    dsimp only
    rw [← state, xz]
  refine ⟨out, ?_, model, ?_⟩
  · let low := scalar.set 0#usize (scalar[0]! &&& 252#u8)
    have ek : Array.update low 55#usize (low[55]! ||| 128#u8) = ok k :=
      update_ok low 55#usize _ (by decide)
    have elow : Array.update scalar 0#usize (scalar[0]! &&& 252#u8) = ok low :=
      update_ok scalar 0#usize _ (by decide)
    have e0 : Array.index_usize scalar 0#usize = ok scalar[0]! :=
      index_ok scalar 0#usize (by decide)
    have e55 : Array.index_usize low 55#usize = ok low[55]! :=
      index_ok low 55#usize (by decide)
    simp only [montgomery.x448, e0, lift, bind_ok, elow, e55, ek, ex1, eone, eladder]
    change (do
      let _ ← Array.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket
        U8.Insts.ZeroizeDefaultIsZeroes) k
      let choice ← subtle.Choice.Insts.CoreConvertFromU8.from (choiceOf b)
      let (x, _) ← subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.1 s.2.2.1 choice
      let (z, _) ← subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable s.2.1 s.2.2.2 choice
      let fe ← FieldElement.invert z
      let product ← FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul x fe
      FieldElement.to_bytes product) = ok out
    simp only [eclean, subtle.Choice.Insts.CoreConvertFromU8.from, bind_ok, ex, ez]
    change (do
      let fe ← FieldElement.invert sz.1
      let product ← FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul sx.1 fe
      FieldElement.to_bytes product) = ok out
    simp only [ei, rust_mul_trait, ef, eo, bind_ok]
  · rw [lo]
    exact (toField final).isLt

theorem rust_x448_bytes_spec (scalar u : Array U8 56#usize) :
    ∃ out, montgomery.x448 scalar u = ok out ∧
      toByteVector out = Curve448Math.Montgomery.x448Bytes (toByteVector scalar) (toByteVector u) := by
  obtain ⟨out, er, hr, _⟩ := rust_x448_spec scalar u
  refine ⟨out, er, ?_⟩
  unfold Curve448Math.Montgomery.x448Bytes
  rw [leBytes_toByteVector scalar, leBytes_toByteVector u, ← hr, ← leBytes_toByteVector out,
    Curve448Math.toLEBytes_leBytes]

theorem rust_x448_curve_spec (scalar u out : Array U8 56#usize)
    (h : montgomery.x448 scalar u = ok out) (P : MPoint)
    (hu : mU P = residue (bytesToNat u)) :
    residue (bytesToNat out) = mU (mMul (clamp448 (bytesToNat scalar)) P) := by
  obtain ⟨r, er, hr, _⟩ := rust_x448_spec scalar u
  have e : r = out := Result.ok_injective (er.symm.trans h)
  subst r
  rw [hr, x448_spec _ _ P hu]
  exact Fin.ext (Nat.mod_eq_of_lt (mU (mMul (clamp448 (bytesToNat scalar)) P)).isLt)

/-- The RFC 7748 basepoint encoding, with low byte 5 and all other bytes zero. -/
def x448BasepointBytes : Array U8 56#usize := (Array.repeat 56#usize 0#u8).set 0#usize 5#u8

private theorem zero_digits (n : Nat) : leDigits 256 n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [leDigits, ih, Nat.mul_zero, Nat.add_zero]

theorem x448_basepoint_value : bytesToNat x448BasepointBytes = 5 := by
  rw [bytes_split]
  have low : x448BasepointBytes[0]!.val = 5 := by
    unfold x448BasepointBytes
    rw [read_set _ 0#usize _ 0 rfl (by decide)]
    rfl
  have zero (i : Nat) (hi : i < 56) (h0 : i ≠ 0) : x448BasepointBytes[i]!.val = 0 := by
    unfold x448BasepointBytes
    rw [Array.getElem!_Nat_set_ne _ 0#usize i _ (Ne.symm h0), read_repeat (n := 56#usize) _ i hi]
    rfl
  rw [low, zero 55 (by decide) (by decide),
    leDigits_congr 256 54 (g := fun _ => 0) (fun i hi => zero (i+1) (by omega) (by omega)), zero_digits]
  rfl

theorem rust_x448_base_spec (scalar : Array U8 56#usize) :
    ∃ out, montgomery.x448_base scalar = ok out ∧
      montgomery.x448 scalar x448BasepointBytes = ok out ∧
      bytesToNat out = x448 (bytesToNat scalar) 5 ∧ bytesToNat out < p := by
  obtain ⟨out, er, hr, hp⟩ := rust_x448_spec scalar x448BasepointBytes
  have base : montgomery.X448_BASEPOINT_BYTES = ok x448BasepointBytes := by
    unfold montgomery.X448_BASEPOINT_BYTES
    exact update_ok _ _ _ (by decide)
  exact ⟨out, by simp only [montgomery.x448_base, base, bind_ok, er], er, by simpa only [x448_basepoint_value] using hr, hp⟩

theorem rust_montgomery_point_mul_clamped_spec
    (point : montgomery.MontgomeryPoint) (scalar : Array U8 56#usize) :
    ∃ out, montgomery.MontgomeryPoint.mul_clamped point scalar = ok out ∧
      montgomery.x448 scalar point = ok out ∧
      bytesToNat out = x448 (bytesToNat scalar) (bytesToNat point) ∧
      bytesToNat out < p := by
  obtain ⟨out, er, hr, hp⟩ := rust_x448_spec scalar point
  exact ⟨out, by simp only [montgomery.MontgomeryPoint.mul_clamped, er, bind_ok], er, hr, hp⟩

private theorem byte_array_ct_eq (a b : Array U8 56#usize) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq curve448.U8.Insts.SubtleConstantTimeEq
        a.to_slice b.to_slice =
      ok (if a = b then 1#u8 else 0#u8) := by
  apply array_ct_eq_spec
  intro x y
  simp [_root_.U8.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]

theorem rust_montgomery_point_ct_eq_spec (a b : montgomery.MontgomeryPoint) :
    montgomery.MontgomeryPoint.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp only [montgomery.MontgomeryPoint.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    byte_array_ct_eq]

theorem rust_shared_secret_ct_eq_spec (a b : montgomery.SharedSecret) :
    montgomery.SharedSecret.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if a = b then 1#u8 else 0#u8) := by
  simp only [montgomery.SharedSecret.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    byte_array_ct_eq]

private def selectByte (a b c : U8) : U8 :=
  a ^^^ (U8.wrapping_sub 0#u8 c &&& (a ^^^ b))

private theorem select_byte_zero (a b : U8) : selectByte a b 0#u8 = a := by
  apply UScalar.eq_of_val_eq
  change (a.val ^^^ (0 &&& (a.val ^^^ b.val))) = a.val
  simp

private theorem select_byte_one (a b : U8) : selectByte a b 1#u8 = b := by
  apply UScalar.eq_of_val_eq
  change (a.val ^^^ (255 &&& (a.val ^^^ b.val))) = b.val
  have hh : a.val ^^^ b.val < 2^8 := Nat.xor_lt_two_pow a.bv.isLt b.bv.isLt
  rw [Nat.and_comm 255, show (255 : Nat) = 2^8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hh, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

private theorem select_bytes_loop (a b : Array U8 56#usize) (c : U8) :
    ∃ r, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select
        a b c = ok r ∧ ∀ i < 56, r[i]! = selectByte a[i]! b[i]! c := by
  let body (s : Array U8 56#usize × Array U8 56#usize × Array U8 56#usize × Usize) :=
    montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body
      c s.1 s.2.1 s.2.2.1 s.2.2.2
  obtain ⟨r, er, hr⟩ := array_write_loop_spec body (fun out i => (a, b, out, i))
    (fun i => selectByte a[i]! b[i]! c)
    (fun out i h => by
      have hlt : i.val < 56 := h
      let j := Usize.ofNat (i.val + 1) (Nat.le_trans (by omega : i.val + 1 ≤ 56) (by decide))
      have ej : i + 1#usize = ok j := next_index _ _ _
      exact ⟨j, rfl, by
        simp only [body, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
          show i < 56#usize from h, ite_true, index_ok _ i h,
          _root_.U8.Insts.SubtleConditionallySelectable.conditional_select, bind_ok, update_ok _ i _ h, ej]
        rfl⟩)
    (fun out i h => by simp only [body,
      montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
      show ¬ i < 56#usize from Nat.not_lt.mpr h, ite_false])
    (Array.repeat 56#usize 0#u8) 0#usize (by decide)
    (fun _ h => (Nat.not_lt_zero _ h).elim)
  refine ⟨r, ?_, hr⟩
  unfold montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select
    montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select_loop
  exact (congrArg (fun x => Std.bind x ok) er).trans (bind_ok r ok)

theorem rust_montgomery_point_conditional_select_spec (a b : montgomery.MontgomeryPoint) (c : U8) :
    ∃ r, montgomery.MontgomeryPoint.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) := by
  obtain ⟨r, er, hr⟩ := select_bytes_loop a b c
  refine ⟨r, er, ?_, ?_⟩
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi, h, select_byte_zero]
  · intro h
    apply array_ext_of_reads
    intro i hi
    rw [hr i hi, h, select_byte_one]

theorem rust_shared_secret_conditional_select_spec (a b : montgomery.SharedSecret) (c : U8) :
    ∃ r, montgomery.SharedSecret.Insts.SubtleConditionallySelectable.conditional_select a b c = ok r ∧
      (c = 0#u8 → r = a) ∧ (c = 1#u8 → r = b) :=
  rust_montgomery_point_conditional_select_spec a b c

/-- The extracted `SharedSecret` is represented by its stored byte array. -/
theorem rust_diffie_hellman_spec (secret : Array U8 56#usize) (peer : montgomery.MontgomeryPoint) :
    ∃ opt out, montgomery.diffie_hellman secret peer = ok opt ∧
      montgomery.x448 secret peer = ok out ∧ opt.value = out ∧
      bytesToNat out = x448 (bytesToNat secret) (bytesToNat peer) ∧ bytesToNat out < p ∧
      (opt.flag = 1#u8 ↔ out ≠ Array.repeat 56#usize 0#u8) ∧
      (opt.flag = 0#u8 ↔ out = Array.repeat 56#usize 0#u8) := by
  obtain ⟨out, er, hr, hp⟩ := rust_x448_spec secret peer
  let zeros := Array.repeat 56#usize 0#u8
  let flag : U8 := if out = zeros then 0#u8 else 1#u8
  have neq : (0#u8 : U8) ≠ 1#u8 := by decide
  refine ⟨⟨out, flag⟩, out, ?_, er, rfl, hr, hp, ?_, ?_⟩
  · simp only [montgomery.diffie_hellman, er, bind_ok, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, byte_array_ct_eq,
      subtle.Choice.Insts.CoreOpsBitNotChoice.not, subtle.CtOption.new, flag, zeros]
    split <;> rfl
  · simp [flag, zeros, neq]
  · simp [flag, zeros, Ne.symm neq]

end Curve448Core.MontgomeryProofs
