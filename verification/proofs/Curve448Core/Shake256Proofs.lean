import Curve448Core.FieldCompleteProofs
import Curve448Math.Shake256

open Aeneas Aeneas.Std Result ControlFlow
open curve448

namespace Curve448Core.Shake256Proofs

open FieldProofs (add_ok index_ok loop_last loop_next next_index read_make read_repeat read_set update_ok)
open FieldCompleteProofs (array_ext_of_reads)

open Curve448Math.Shake256

set_option maxRecDepth 4000
set_option maxHeartbeats 250000
set_option Elab.async false

def toByte (x : U8) : UInt8 := UInt8.ofBitVec x.bv

def fromByte (x : UInt8) : U8 := ⟨x.toBitVec⟩

def toWord (x : U64) : UInt64 := UInt64.ofBitVec x.bv

def toState (s : Array U64 25#usize) : State :=
  Vector.ofFn fun i => toWord s[i.val]!

theorem toByte_fromByte (x : UInt8) : toByte (fromByte x) = x := by
  cases x
  rfl

theorem fromByte_toByte (x : U8) : fromByte (toByte x) = x := by
  cases x
  rfl

private theorem toState_get (s : Array U64 25#usize) (i : Nat) (hi : i < 25) :
    (toState s)[i] = toWord s[i]! := Vector.getElem_ofFn hi

private theorem toWord_xor (a b : U64) : toWord (a ^^^ b) = toWord a ^^^ toWord b := rfl
private theorem toWord_and (a b : U64) : toWord (a &&& b) = toWord a &&& toWord b := rfl
private theorem toWord_not (a : U64) : toWord (~~~a) = ~~~(toWord a) := rfl
private theorem toWord_rotate (a : U64) (n : U32) :
    toWord (core.num.U64.rotate_left a n) = rotate (toWord a) n.val := rfl

local macro "simp_mir" "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only [
    $ds,*, index_ok, update_ok, bind_ok, lift, next_index, UScalar.ofNatCore_val_eq,
    ↓read_set, ↓Array.getElem!_Nat_set_ne, read_make, read_repeat,
    List.getElem!_cons_zero, List.getElem!_cons_nzero,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceMod, Nat.reduceDiv,
    ite_true, ite_false, ↓ite_eq_left, ↓ite_eq_right])

local macro "run_steps" n:num "[" ds:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| (
    iterate $n (apply loop_next; · simp_mir [$ds,*] <;> rfl)
    apply loop_last
    simp_mir [$ds,*] <;> rfl))

private theorem parity_loop (s : Array U64 25#usize) :
    ∃ p, shake256.keccak_f1600_loop0_loop0 s (Array.repeat 5#usize 0#u64) 0#usize = ok p ∧
      ∀ x : Fin 5, toWord p[x.val]! = columnParity (toState s) x := by
  refine ⟨_, by
    unfold shake256.keccak_f1600_loop0_loop0
    run_steps 5 [shake256.keccak_f1600_loop0_loop0.body], ?_⟩
  intro x
  fin_cases x <;> simp_mir [columnParity, lane, toState, Vector.getElem_ofFn,
    toWord_xor] <;> rfl

private theorem theta_loop (s : Array U64 25#usize) (d : Array U64 5#usize) :
    ∃ t, shake256.keccak_f1600_loop0_loop1 s d 0#usize = ok t ∧
      ∀ i : Fin 25, toWord t[i.val]! = toWord s[i.val]! ^^^ toWord d[i.val % 5]! := by
  refine ⟨_, by
    unfold shake256.keccak_f1600_loop0_loop1
    run_steps 5 [shake256.keccak_f1600_loop0_loop1.body], ?_⟩
  intro i
  fin_cases i <;> simp_mir [toWord_xor]

private def piSource (i : Nat) : Nat := (i % 5 + (3 * (i / 5)) % 5) % 5 + 5 * (i % 5)

private theorem pi_get (s : State) (i : Nat) (hi : i < 25) :
    (pi s)[i] = s[piSource i]'(by unfold piSource; omega) :=
  Vector.getElem_ofFn hi

private theorem rho_get (s : State) (i : Nat) (hi : i < 25) :
    (rho s)[i] = rotate s[i] rhoOffsets[i] := Vector.getElem_ofFn hi

private theorem rho_pi_reads (s : Array U64 25#usize) :
    ∃ t, shake256.keccak_f1600_loop0_loop2 s (Array.repeat 25#usize 0#u64) 0#usize = ok t ∧
      ∀ j : Fin 25, toWord t[j.val]! =
        rotate (toWord s[piSource j.val]!) rhoOffsets.toArray[piSource j.val]! := by
  refine ⟨_, by
    unfold shake256.keccak_f1600_loop0_loop2
    run_steps 25 [shake256.keccak_f1600_loop0_loop2.body, shake256.PI, shake256.RHO], ?_⟩
  intro j
  fin_cases j <;> simp_mir [piSource, toWord_rotate] <;> rfl

private theorem rho_pi_loop (s : Array U64 25#usize) :
    ∃ t, shake256.keccak_f1600_loop0_loop2 s (Array.repeat 25#usize 0#u64) 0#usize = ok t ∧
      toState t = pi (rho (toState s)) := by
  obtain ⟨t, et, ht⟩ := rho_pi_reads s
  refine ⟨t, et, ?_⟩
  apply Vector.ext
  intro i hi
  have hs : piSource i < 25 := by unfold piSource; omega
  have ha : piSource i < rhoOffsets.toArray.size := by simpa using hs
  calc
    (toState t)[i] = toWord t[i]! := toState_get t i hi
    _ = rotate (toWord s[piSource i]!) rhoOffsets.toArray[piSource i]! := ht ⟨i, hi⟩
    _ = rotate (toState s)[piSource i] rhoOffsets[piSource i] :=
      congrArg₂ rotate (toState_get s (piSource i) hs).symm
        (getElem!_pos rhoOffsets.toArray (piSource i) ha)
    _ = (rho (toState s))[piSource i] := (rho_get _ _ hs).symm
    _ = (pi (rho (toState s)))[i] := (pi_get _ _ hi).symm

private def rowLane (i k : Nat) : Nat := (i % 5 + k) % 5 + 5 * (i / 5)

private theorem chi_get (s : State) (i : Nat) (hi : i < 25) :
    (chi s)[i] = s[i] ^^^
      (~~~s[rowLane i 1]'(by unfold rowLane; omega) &&&
        s[rowLane i 2]'(by unfold rowLane; omega)) :=
  Vector.getElem_ofFn hi

private theorem chi_reads (s t : Array U64 25#usize) :
    ∃ r, shake256.keccak_f1600_loop0_loop3 s t 0#usize = ok r ∧
      ∀ j : Fin 25, toWord r[j.val]! =
        toWord t[j.val]! ^^^ (~~~(toWord t[rowLane j.val 1]!) &&& toWord t[rowLane j.val 2]!) := by
  refine ⟨_, by
    unfold shake256.keccak_f1600_loop0_loop3
    run_steps 5 [shake256.keccak_f1600_loop0_loop3.body], ?_⟩
  intro j
  fin_cases j <;> simp_mir [rowLane, toWord_xor, toWord_and, toWord_not]

private theorem chi_loop (s t : Array U64 25#usize) :
    ∃ r, shake256.keccak_f1600_loop0_loop3 s t 0#usize = ok r ∧ toState r = chi (toState t) := by
  obtain ⟨r, er, hr⟩ := chi_reads s t
  refine ⟨r, er, ?_⟩
  apply Vector.ext
  intro i hi
  have h₁ : rowLane i 1 < 25 := by unfold rowLane; omega
  have h₂ : rowLane i 2 < 25 := by unfold rowLane; omega
  calc
    (toState r)[i] = toWord r[i]! := toState_get r i hi
    _ = _ := hr ⟨i, hi⟩
    _ = (toState t)[i] ^^^
        (~~~(toState t)[rowLane i 1] &&& (toState t)[rowLane i 2]) :=
      congrArg₂ UInt64.xor (toState_get t i hi).symm
        (congrArg₂ UInt64.land (congrArg UInt64.complement (toState_get t _ h₁).symm)
          (toState_get t _ h₂).symm)
    _ = (chi (toState t))[i] := (chi_get _ _ hi).symm

private def deltas (p : Array U64 5#usize) : Array U64 5#usize :=
  Array.make 5#usize [
    p[4]! ^^^ core.num.U64.rotate_left p[1]! 1#u32,
    p[0]! ^^^ core.num.U64.rotate_left p[2]! 1#u32,
    p[1]! ^^^ core.num.U64.rotate_left p[3]! 1#u32,
    p[2]! ^^^ core.num.U64.rotate_left p[4]! 1#u32,
    p[3]! ^^^ core.num.U64.rotate_left p[0]! 1#u32
  ]

private theorem deltas_get (s : Array U64 25#usize) (p : Array U64 5#usize)
    (hp : ∀ x : Fin 5, toWord p[x.val]! = columnParity (toState s) x) (x : Fin 5) : toWord (deltas p)[x.val]! =
      columnParity (toState s) (x + 4) ^^^ rotate (columnParity (toState s) (x + 1)) 1 := by
  fin_cases x <;> simp_mir [deltas, toWord_xor, toWord_rotate]
  · exact congrArg₂ (· ^^^ ·) (hp 4) (congrArg (rotate · 1) (hp 1))
  · exact congrArg₂ (· ^^^ ·) (hp 0) (congrArg (rotate · 1) (hp 2))
  · exact congrArg₂ (· ^^^ ·) (hp 1) (congrArg (rotate · 1) (hp 3))
  · exact congrArg₂ (· ^^^ ·) (hp 2) (congrArg (rotate · 1) (hp 4))
  · exact congrArg₂ (· ^^^ ·) (hp 3) (congrArg (rotate · 1) (hp 0))

private theorem theta_get (s : State) (i : Nat) (hi : i < 25) :
    (theta s)[i] = s[i] ^^^
      (columnParity s ((⟨i % 5, by omega⟩ : Fin 5) + 4) ^^^
        rotate (columnParity s ((⟨i % 5, by omega⟩ : Fin 5) + 1)) 1) :=
  Vector.getElem_ofFn hi

private theorem theta_spec (s : Array U64 25#usize) (p : Array U64 5#usize)
    (hp : ∀ x : Fin 5, toWord p[x.val]! = columnParity (toState s) x) :
    ∃ t, shake256.keccak_f1600_loop0_loop1 s (deltas p) 0#usize = ok t ∧
      toState t = theta (toState s) := by
  obtain ⟨t, ht, laneEq⟩ := theta_loop s (deltas p)
  refine ⟨t, ht, ?_⟩
  apply Vector.ext
  intro i hi
  calc
    (toState t)[i] = toWord t[i]! := toState_get t i hi
    _ = _ := laneEq ⟨i, hi⟩
    _ = _ := congrArg₂ UInt64.xor (toState_get s i hi).symm (deltas_get s p hp ⟨i % 5, by omega⟩)
    _ = (theta (toState s))[i] := (theta_get _ _ hi).symm

private theorem rc_eq (i : Nat) (hi : i < 24) :
    toWord shake256.RC[i]! = keccakRC.toArray[i]! := by
  have h : shake256.RC.val.map toWord = keccakRC.toList := by
    rw [shake256.RC]
    decide
  have ha : i < shake256.RC.val.length := by simpa using hi
  have hb : i < keccakRC.toArray.size := by simpa using hi
  have hm : i < (shake256.RC.val.map toWord).length := by simpa using ha
  have he := congrArg (fun xs : List UInt64 => xs[i]!) h
  have hf : i < keccakRC.toList.length := by simpa using hi
  rw [getElem!_pos (shake256.RC.val.map toWord) i hm, List.getElem_map,
    getElem!_pos keccakRC.toList i hf] at he
  rw [Array.getElem!_Nat_eq, getElem!_pos shake256.RC.val i ha, getElem!_pos keccakRC.toArray i hb]
  exact he

private theorem toState_set_zero (s : Array U64 25#usize) (x : U64) :
    toState (s.set 0#usize x) = (toState s).set 0 (toWord x) := by
  apply Vector.ext
  intro i hi
  by_cases he : i = 0
  · subst i
    simp_mir [toState, Vector.getElem_ofFn, Vector.getElem_set_self]
  · simp_mir [toState, Vector.getElem_ofFn, Vector.getElem_set, he]
    exact congrArg toWord (Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm he))

private theorem round_body (s : Array U64 25#usize) (r : Usize) (hr : r.val < 24) :
    ∃ t j, shake256.keccak_f1600_loop0.body s r = ok (cont (t, j)) ∧
      j.val = r.val + 1 ∧ toState t = keccakRound (toState s) r.val := by
  obtain ⟨p, ep, hp⟩ := parity_loop s
  obtain ⟨t, et, ht⟩ := theta_spec s p hp
  obtain ⟨u, eu, hu⟩ := rho_pi_loop t
  obtain ⟨v, ev, hv⟩ := chi_loop t u
  have hc : r.val + 1 ≤ UScalar.cMax .Usize :=
    Nat.le_trans (by omega : r.val + 1 ≤ 24) (by decide)
  refine ⟨v.set 0#usize (v[0]! ^^^ shake256.RC[r.val]!),
    Usize.ofNat (r.val + 1) hc, ?_, rfl, ?_⟩
  · have hlt : r < 24#usize := hr
    simp only [deltas] at et
    have hr' : r.val < (24#usize).val := hr
    simp_mir [shake256.keccak_f1600_loop0.body, ite_eq_left hlt, ep, et, eu, ev,
      next_index r 1#usize hc, index_ok shake256.RC r hr']
  · have hχ : toState v = chi (pi (rho (theta (toState s)))) :=
      hv.trans (congrArg chi (hu.trans (congrArg (fun state => pi (rho state)) ht)))
    calc
      toState (v.set 0#usize (v[0]! ^^^ shake256.RC[r.val]!)) =
          iota (toState v) r.val :=
        (toState_set_zero _ _).trans
          (congrArg (fun w => (toState v).set 0 w)
            (congrArg₂ UInt64.xor (toState_get v 0 (by decide)).symm (rc_eq r.val hr)))
      _ = _ := (congrArg (fun state => iota state r.val) hχ).trans (keccakRound_eq _ _).symm

private theorem rounds_spec (s : Array U64 25#usize) (r : Usize) (hr : r.val ≤ 24) :
    ∃ t, shake256.keccak_f1600_loop0 s r = ok t ∧
      toState t = rounds (toState s) r.val (24 - r.val) := by
  unfold shake256.keccak_f1600_loop0
  by_cases h : r.val < 24
  · obtain ⟨t, j, e, hj, ht⟩ := round_body s r h
    obtain ⟨u, eu, hu⟩ := rounds_spec t j (by omega)
    have hcount : 24 - r.val = (24 - j.val) + 1 := by omega
    refine ⟨u, loop_next e eu, ?_⟩
    rw [hcount, rounds_succ, hu, ht, ← hj]
  · have hlt : ¬ r < 24#usize := h
    have hr' : 24 - r.val = 0 := by omega
    exact ⟨s, loop_last (by simp only [shake256.keccak_f1600_loop0.body, hlt, ite_false]),
      by rw [hr']; rfl⟩
termination_by 24 - r.val

theorem keccak_f1600_spec (s : Array U64 25#usize) :
    ∃ t, shake256.keccak_f1600 s = ok t ∧ toState t = keccakF1600 (toState s) :=
  rounds_spec s 0#usize (by decide)

private theorem clone_array {α : Type} {N : Usize} (a : Array α N)
    (inst : core.clone.Clone α) (h : ∀ b, inst.clone b = ok b) :
    core.array.CloneArray.clone inst a = ok a := by
  have hspec := core.array.CloneArray.clone_spec inst a (fun x _ => h x)
  cases e : core.array.CloneArray.clone inst a <;> simp_all [WP.spec_ok]

theorem clone_spec (st : shake256.Shake256) :
    shake256.Shake256.Insts.CoreCloneClone.clone st = ok st := by
  cases st with
  | mk state buf pos =>
    rw [shake256.Shake256.Insts.CoreCloneClone.clone,
      clone_array state core.clone.CloneU64 (fun _ => rfl), bind_ok,
      clone_array buf core.clone.CloneU8 (fun _ => rfl), bind_ok]
    simp only [core.clone.impls.CloneUsize.clone, lift, bind_ok]

def empty : shake256.Shake256 :=
  ⟨Array.repeat 25#usize 0#u64, Array.repeat 136#usize 0#u8, 0#usize⟩

private theorem array_zeroize {α : Type} {N : Usize} (a : Array α N)
    (inst : zeroize.Zeroize α) (z : α) (hz : ∀ x, inst.zeroize x = ok z) :
    Array.Insts.ZeroizeZeroize.zeroize inst a = ok (Array.repeat N z) := by
  open Aeneas.Data.ListN in
  have h {n : Nat} (xs : ListN α n) :
      ∃ ys, zeroize.Zeroize.arrayElements inst xs = ok ys ∧
        ys.toList = List.replicate n z := by
    induction xs with
    | nil => exact ⟨.nil, rfl, rfl⟩
    | cons x xs ih =>
      obtain ⟨ys, hy, hl⟩ := ih
      exact ⟨.cons z ys, by simp only [zeroize.Zeroize.arrayElements, hz, hy, bind_ok],
        by simp only [ListN.toList, List.replicate_succ, hl]⟩
  obtain ⟨cells, hc, hl⟩ := h a.list
  simp only [Array.Insts.ZeroizeZeroize.zeroize, hc, bind_ok]
  congr 1
  apply Std.Array.ext
  rw [Array.repeat_val]
  exact hl

theorem zeroize_spec (st : shake256.Shake256) :
    shake256.Shake256.Insts.ZeroizeZeroize.zeroize st = ok empty := by
  rw [shake256.Shake256.Insts.ZeroizeZeroize.zeroize,
    array_zeroize st.state (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) 0#u64 (fun _ => rfl),
    bind_ok,
    array_zeroize st.buf (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) 0#u8 (fun _ => rfl),
    bind_ok]
  rw [show zeroize.Zeroize.Blanket.zeroize Usize.Insts.ZeroizeDefaultIsZeroes st.pos =
    ok 0#usize from rfl, bind_ok]
  rfl

theorem drop_spec (st : shake256.Shake256) :
    shake256.Shake256.Insts.CoreOpsDropDrop.drop st = ok empty := by
  rw [← zeroize_spec st]
  rfl

/-! ### Absorption -/

private theorem rate_val : shake256.RATE.val = 136 := by rw [shake256.RATE]; decide

private theorem usize_add_one (i : Usize) (h : i.val + 1 < 2^UScalarTy.Usize.numBits) :
    ∃ j : Usize, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  ⟨_, add_ok i 1#usize h, rfl⟩

private theorem usize_bits : 32 ≤ UScalarTy.Usize.numBits := System.Platform.le_numBits

private theorem usize_capacity : 136 < 2^UScalarTy.Usize.numBits :=
  Nat.lt_of_lt_of_le (by decide : 136 < 2^32) (Nat.pow_le_pow_right (by decide) usize_bits)

private theorem shr3 (i : Usize) :
    ∃ j : Usize, i >>> 3#i32 = ok j ∧ j.val = i.val / 8 := by
  refine ⟨⟨i.bv >>> (3 : Nat)⟩, ?_, ?_⟩
  · change UScalar.shiftRight_IScalar .. = _
    simp only [UScalar.shiftRight_IScalar, UScalar.shiftRight,
      show (3#i32).val ≥ 0 by decide, show (3#i32).toNat = 3 by decide,
      show 3 < UScalarTy.Usize.numBits by have := usize_bits; omega, ite_true]
    rfl
  · change (i.bv >>> (3 : Nat)).toNat = i.val / 8
    rw [BitVec.toNat_ushiftRight]
    exact Nat.shiftRight_eq_div_pow i.val 3

private theorem shift_amount (i : Usize) :
    ∃ j : Usize, (i &&& 7#usize) <<< 3#i32 = ok j ∧ j.val = 8 * (i.val % 8) := by
  refine ⟨⟨(i &&& 7#usize).bv <<< (3 : Nat)⟩, ?_, ?_⟩
  · change UScalar.shiftLeft_IScalar .. = _
    simp only [UScalar.shiftLeft_IScalar, UScalar.shiftLeft,
      show (3#i32).val ≥ 0 by decide, show (3#i32).toNat = 3 by decide,
      show 3 < UScalarTy.Usize.numBits by have := usize_bits; omega, ite_true]
    rfl
  · have h : (i &&& 7#usize).val = i.val % 8 := Nat.and_two_pow_sub_one_eq_mod i.val 3
    change ((i &&& 7#usize).bv <<< (3 : Nat)).toNat = _
    rw [BitVec.toNat_shiftLeft, show (i &&& 7#usize).bv.toNat = (i &&& 7#usize).val from rfl,
      h, Nat.shiftLeft_eq]
    have he := Nat.mod_lt i.val (by decide : 0 < 8)
    have hc := usize_capacity
    rw [Nat.mod_eq_of_lt (by omega : (i.val % 8) * 2^3 < 2^UScalarTy.Usize.numBits)]
    omega

private theorem shift_left_byte (b : U8) (j : Usize) (hj : j.val < 64) :
    core.convert.num.FromU64U8.from b <<< j =
      ok (UScalar.mk (ty := .U64) (b.bv.setWidth 64 <<< j.val)) := by
  change UScalar.shiftLeft _ _ = _
  simp only [UScalar.shiftLeft, UScalarTy.U64_numBits_eq, hj, ite_true]
  rfl

private theorem shift_right_word (w : U64) (j : Usize) (hj : j.val < 64) :
    w >>> j = ok (UScalar.mk (ty := .U64) (w.bv >>> j.val)) := by
  change UScalar.shiftRight _ _ = _
  simp only [UScalar.shiftRight, UScalarTy.U64_numBits_eq, hj, ite_true]
  rfl

private theorem toState_set (s : Array U64 25#usize) (i : Usize) (x : U64)
    (hi : i.val < 25) :
    toState (s.set i x) = (toState s).set i.val (toWord x) hi := by
  apply Vector.ext
  intro j hj
  by_cases h : i.val = j
  · subst j
    simp only [toState, Vector.getElem_ofFn, Vector.getElem_set_self]
    exact congrArg toWord (read_set _ _ _ _ rfl hi)
  · simp only [toState, Vector.getElem_ofFn, Vector.getElem_set, h, ite_false]
    exact congrArg toWord (Array.getElem!_Nat_set_ne _ _ _ _ h)

private theorem toState_xorByte (s : Array U64 25#usize) (i : Nat) (j : Usize) (b : U8)
    (hj : j.val = i / 8) (hi : i < 136) :
    toState (s.set j (s[j.val]! ^^^ ⟨b.bv.setWidth 64 <<< (8 * (i % 8))⟩)) =
      xorByte (toState s) i (toByte b) := by
  have h : i / 8 < 25 := by omega
  have hj' : j.val < 25 := by omega
  let word : U64 := ⟨b.bv.setWidth 64 <<< (8 * (i % 8))⟩
  let write (index : Fin 25) (value : UInt64) := (toState s).set index.val value index.isLt
  have hj'' : (⟨j.val, hj'⟩ : Fin 25) = ⟨i / 8, h⟩ := Fin.ext hj
  have hread : toWord s[j.val]! = (toState s)[i / 8] :=
    (congrArg (fun k : Nat => toWord s[k]!) hj).trans (toState_get s (i / 8) h).symm
  have hx := congrArg₂ write hj'' (congrArg (· ^^^ toWord word) hread)
  calc
    toState (s.set j (s[j.val]! ^^^ word)) =
        write ⟨j.val, hj'⟩ (toWord (s[j.val]! ^^^ word)) := toState_set s j _ hj'
    _ = write ⟨i / 8, h⟩ ((toState s)[i / 8] ^^^ toWord word) := hx
    _ = xorByte (toState s) i (toByte b) := by
      by_cases hz : toByte b = 0
      · have hb : b = 0#u8 :=
          (fromByte_toByte b).symm.trans (congrArg fromByte hz)
        subst b
        have hzero : (⟨(0#u8).bv.setWidth 64 <<< (8 * (i % 8))⟩ : U64) = 0#u64 := by
          change UScalar.mk (ty := .U64) ((0 : BitVec 64) <<< (8 * (i % 8))) = _
          simp
          rfl
        simp only [xorByte, ite_eq_left hz, write, word, hzero, show toWord 0#u64 = 0 from rfl,
          UInt64.xor_zero, Vector.set_getElem_self]
      · simp only [xorByte, ite_eq_right hz, dite_eq_left h, write]
        rfl

private theorem absorb_step (st : shake256.Shake256) (i : Usize) (hi : i.val < 136) :
    ∃ t j, shake256.Shake256.absorb_block_loop.body st i = ok (cont (t, j)) ∧
      j.val = i.val + 1 ∧ t.buf = st.buf ∧ t.pos = st.pos ∧
      toState t.state = xorByte (toState st.state) i.val (toByte st.buf[i.val]!) := by
  obtain ⟨lane, eLane, hLane⟩ := shr3 i
  obtain ⟨shift, eShift, hShift⟩ := shift_amount i
  obtain ⟨j, ej, hj⟩ := usize_add_one i (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ 136) usize_capacity)
  let w : U64 := ⟨st.buf[i.val]!.bv.setWidth 64 <<< (8 * (i.val % 8))⟩
  refine ⟨{ st with state := st.state.set lane (st.state[lane.val]! ^^^ w) }, j,
    ?_, hj, rfl, rfl, toState_xorByte _ _ _ _ hLane hi⟩
  have hlt : i < shake256.RATE := by change i.val < shake256.RATE.val; rwa [rate_val]
  have hs := shift_left_byte st.buf[i.val]! shift (by omega)
  have hB : i.val < (136#usize).val := hi
  have hL : lane.val < (25#usize).val := by change lane.val < 25; omega
  simp only [shake256.Shake256.absorb_block_loop.body, ite_eq_left hlt, eLane, eShift, ej, lift,
    index_ok st.buf i hB, index_ok st.state lane hL, hs,
    update_ok st.state lane _ hL, bind_ok, hShift, w]

private theorem absorb_loop (st : shake256.Shake256) (i : Usize) (hi : i.val ≤ 136) :
    ∃ t, shake256.Shake256.absorb_block_loop st i = ok t ∧
      t.buf = st.buf ∧ t.pos = st.pos ∧
      toState t.state = xorBytes (toState st.state) i.val ((st.buf.val.drop i.val).map toByte) := by
  unfold shake256.Shake256.absorb_block_loop
  by_cases h : i.val < 136
  · obtain ⟨u, j, eu, hj, hb, hp, hs⟩ := absorb_step st i h
    obtain ⟨t, et, bt, pt, ht⟩ := absorb_loop u j (by omega)
    have hd : st.buf.val.drop i.val = st.buf[i.val]! :: st.buf.val.drop (i.val + 1) := by
      have h' : i.val < st.buf.val.length := by simpa using h
      rw [Array.getElem!_Nat_eq, getElem!_pos st.buf.val i.val h']
      exact List.drop_eq_getElem_cons h'
    refine ⟨t, loop_next eu et, bt.trans hb, pt.trans hp, ?_⟩
    calc
      toState t.state = xorBytes (toState u.state) j.val ((u.buf.val.drop j.val).map toByte) := ht
      _ = xorBytes (xorByte (toState st.state) i.val (toByte st.buf[i.val]!))
          (i.val + 1) ((st.buf.val.drop (i.val + 1)).map toByte) :=
        (congrArg (fun state => xorBytes state j.val ((u.buf.val.drop j.val).map toByte)) hs).trans
          (congrArg₂ (xorBytes (xorByte (toState st.state) i.val (toByte st.buf[i.val]!))) hj
            (congrArg₂ (fun (buf : Array U8 136#usize) k => (buf.val.drop k).map toByte) hb hj))
      _ = xorBytes (toState st.state) i.val
          ((st.buf[i.val]! :: st.buf.val.drop (i.val + 1)).map toByte) := by
        simp only [List.map_cons, xorBytes]
      _ = xorBytes (toState st.state) i.val ((st.buf.val.drop i.val).map toByte) :=
        congrArg (fun bytes : List U8 => xorBytes (toState st.state) i.val (bytes.map toByte)) hd.symm
  · have he : i.val = 136 := by omega
    have hlt : ¬ i < shake256.RATE := by change ¬ i.val < shake256.RATE.val; rwa [rate_val]
    refine ⟨st, loop_last (by simp only [shake256.Shake256.absorb_block_loop.body, hlt, ite_false]),
      rfl, rfl, ?_⟩
    have hd : st.buf.val.drop i.val = [] := List.drop_eq_nil_of_le (by simpa using he.ge)
    rw [hd]
    rfl
termination_by 136 - i.val

theorem absorb_block_spec (st : shake256.Shake256) :
    ∃ t, shake256.Shake256.absorb_block st = ok t ∧
      t.buf = st.buf ∧ t.pos = st.pos ∧
      toState t.state = absorbBlock (toState st.state) (st.buf.val.map toByte) := by
  obtain ⟨u, eu, hb, hp, hs⟩ := absorb_loop st 0#usize (by decide)
  obtain ⟨v, ev, hv⟩ := keccak_f1600_spec u.state
  exact ⟨{ u with state := v }, by simp only [shake256.Shake256.absorb_block, eu, ev, bind_ok],
    hb, hp, by simpa only [absorbBlock, show (0#usize).val = 0 from rfl, List.drop_zero] using hv.trans (congrArg keccakF1600 hs)⟩

private def Represents (st : shake256.Shake256) (a : AbsorbState) : Prop :=
  toState st.state = a.state ∧ st.pos.val = a.pending.length ∧ st.pos.val < rate ∧
    st.buf.val.map toByte = a.pending ++ List.replicate (rate - a.pending.length) 0

/-- The lanes contain the absorbed full blocks. The buffer contains the final
partial block, followed by zero bytes, and the cursor is its length. -/
def ValidSponge (st : shake256.Shake256) (absorbed : List U8) : Prop :=
  Represents st (absorb (absorbed.map toByte))

private theorem empty_buffer :
    (Array.repeat 136#usize (0#u8)).val.map toByte = List.replicate rate 0 := by
  simp only [Array.repeat_val, List.map_replicate, rate]
  rfl

theorem new_spec : shake256.Shake256.new = ok empty ∧ ValidSponge empty [] := by
  refine ⟨rfl, ?_⟩
  refine ⟨?_, rfl, by decide, empty_buffer⟩
  apply Vector.ext
  intro i hi
  change (toState (Array.repeat 25#usize 0#u64))[i] = zeroState[i]
  simp only [toState, Vector.getElem_ofFn, zeroState, Vector.getElem_replicate]
  rw [read_repeat _ _ hi]
  rfl

private theorem set_next_byte (st : shake256.Shake256) (a : AbsorbState) (b : U8)
    (hp : st.pos.val = a.pending.length) (hb : st.pos.val < rate)
    (hbuf : st.buf.val.map toByte = a.pending ++ List.replicate (rate - a.pending.length) 0) :
    (st.buf.set st.pos b).val.map toByte =
      (a.pending ++ [toByte b]) ++ List.replicate (rate - (a.pending.length + 1)) 0 := by
  have hlen : rate - a.pending.length = (rate - (a.pending.length + 1)) + 1 := by omega
  simp only [Array.set_val_eq, List.map_set, hbuf, hp, List.set_append_right _ _ (Nat.le_refl _),
    Nat.sub_self, hlen, List.replicate_succ, List.set_cons_zero, List.append_assoc, List.singleton_append]

private theorem update_step (st : shake256.Shake256) (a : AbsorbState) (data : Slice U8)
    (i : Usize) (hi : i.val < data.val.length) (h : Represents st a) :
    ∃ t j, shake256.Shake256.update_loop.body data st i = ok (cont (t, j)) ∧
      j.val = i.val + 1 ∧ Represents t (absorbByte a (toByte data.val[i.val])) := by
  obtain ⟨hs, hp, hb, hbuf⟩ := h
  have eb : Slice.index_usize data i = ok data.val[i.val] := by
    unfold Slice.index_usize
    simp only [Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
  have hd : data.val.length < 2^UScalarTy.Usize.numBits := by
    apply Nat.lt_of_le_of_lt data.length_ineq
    rw [Usize.max, Usize.numBits]
    have := usize_capacity
    omega
  obtain ⟨j, ej, hj⟩ := usize_add_one i (by omega)
  obtain ⟨pos, ep, hpos⟩ := usize_add_one st.pos
    (Nat.lt_of_le_of_lt (by unfold rate at hb; omega : st.pos.val + 1 ≤ 136) usize_capacity)
  have hlt : i < Slice.len data := by change i.val < (Slice.len data).val; simpa using hi
  have hposb : st.pos.val < (136#usize).val := hb
  have em : Array.index_mut_usize st.buf st.pos = ok (st.buf[st.pos.val]!, st.buf.set st.pos) := by
    unfold Array.index_mut_usize
    rw [index_ok st.buf st.pos hposb]
    exact bind_ok ..
  let buf := st.buf.set st.pos data.val[i.val]
  have hwrite := set_next_byte st a data.val[i.val] hp hb hbuf
  by_cases hf : pos = shake256.RATE
  · have hfull : a.pending.length + 1 = rate := by
      have he := congrArg UScalar.val hf
      rw [rate_val, hpos, hp] at he
      exact he
    obtain ⟨u, eu, _, _, hu⟩ := absorb_block_spec { st with buf := buf, pos := pos }
    refine ⟨⟨u.state, Array.repeat 136#usize 0#u8, 0#usize⟩, j, ?_, hj, ?_⟩
    · change shake256.Shake256.absorb_block
        { st with buf := st.buf.set st.pos data.val[i.val], pos := pos } = ok u at eu
      simp only [shake256.Shake256.update_loop.body, ite_eq_left hlt, eb, bind_ok, em, ep,
        ite_eq_left hf, ej, uncurry]
      erw [eu]
      simp only [bind_ok, uncurry]
    · have hblock : buf.val.map toByte = a.pending ++ [toByte data.val[i.val]] :=
        hwrite.trans (by simp only [hfull, Nat.sub_self, List.replicate_zero, List.append_nil])
      have hresult : absorbByte a (toByte data.val[i.val]) =
          ⟨absorbBlock a.state (a.pending ++ [toByte data.val[i.val]]), []⟩ := by
        simp only [absorbByte, List.length_append, List.length_singleton, hfull, ite_true]
      erw [hresult]
      refine ⟨?_, rfl, show (0#usize).val < rate by decide, empty_buffer⟩
      dsimp only at hu ⊢
      calc
        toState u.state = absorbBlock (toState st.state) (buf.val.map toByte) := hu
        _ = absorbBlock a.state (a.pending ++ [toByte data.val[i.val]]) :=
          congrArg₂ absorbBlock hs hblock
  · have hpartial : a.pending.length + 1 < rate := by
      have hn : pos.val ≠ 136 := by
        intro he
        apply hf
        exact UScalar.eq_of_val_eq (he.trans rate_val.symm)
      unfold rate at hb ⊢
      omega
    refine ⟨⟨st.state, buf, pos⟩, j, ?_, hj, ?_⟩
    · simp only [shake256.Shake256.update_loop.body, ite_eq_left hlt, eb, bind_ok,
        em, ep, ite_eq_right hf, ej, buf, uncurry]
      rfl
    · simp only [absorbByte, List.length_append, List.length_singleton, ite_eq_right (Nat.ne_of_lt hpartial)]
      have hp' : pos.val = (a.pending ++ [toByte data.val[i.val]]).length := by
        rw [List.length_append, List.length_singleton, hpos, hp]
      have hh : pos.val < rate := by omega
      refine ⟨hs, hp', hh, ?_⟩
      change buf.val.map toByte = (a.pending ++ [toByte data.val[i.val]]) ++
        List.replicate (rate - (a.pending ++ [toByte data.val[i.val]]).length) 0
      erw [List.length_append, List.length_singleton]
      exact hwrite

private theorem update_loop_spec (st : shake256.Shake256) (a : AbsorbState) (data : Slice U8)
    (i : Usize) (_hi : i.val ≤ data.val.length) (h : Represents st a) :
    ∃ t, shake256.Shake256.update_loop st data i = ok t ∧
      Represents t (((data.val.drop i.val).map toByte).foldl absorbByte a) := by
  unfold shake256.Shake256.update_loop
  by_cases he : i.val < data.val.length
  · obtain ⟨u, j, eu, hj, hu⟩ := update_step st a data i he h
    obtain ⟨t, et, ht⟩ := update_loop_spec u _ data j (by omega) hu
    refine ⟨t, loop_next eu et, ?_⟩
    rw [List.drop_eq_getElem_cons he]
    simpa only [List.map_cons, List.foldl_cons, hj] using ht
  · refine ⟨st, loop_last (by simp only [shake256.Shake256.update_loop.body,
      show ¬ i < Slice.len data by change ¬ i.val < (Slice.len data).val; simpa using he, ite_false]), ?_⟩
    simpa [List.drop_eq_nil_of_le (Nat.le_of_not_lt he)] using h
termination_by data.val.length - i.val

theorem update_spec (st : shake256.Shake256) (acc : List U8) (data : Slice U8)
    (h : ValidSponge st acc) :
    ∃ t, shake256.Shake256.update st data = ok t ∧ ValidSponge t (acc ++ data.val) := by
  obtain ⟨t, et, ht⟩ := update_loop_spec st _ data 0#usize (by simp) h
  exact ⟨t, et, by simpa only [ValidSponge, absorb, List.map_append, List.foldl_append,
    show (0#usize).val = 0 from rfl, List.drop_zero] using ht⟩

/-! ### Squeezing -/

private def squeezeTail (s : State) (i n : Nat) : List UInt8 :=
  if i = rate then squeezeFrom (keccakF1600 s) 0 n else squeezeFrom s i n

private theorem squeezeTail_step (s : State) (i n : Nat) (hi : i < rate) :
    squeezeTail s i (n + 1) = readByte s i :: squeezeTail s (i + 1) n := by
  simp only [squeezeTail, ite_eq_right (Nat.ne_of_lt hi), squeezeFrom_succ]

private theorem squeezeTail_zero (s : State) (i : Nat) : squeezeTail s i 0 = [] := by
  unfold squeezeTail
  split <;> rfl

private theorem vector_read! (state : State) (i : Nat) (hi : i < 25) :
    state.toArray[i]! = state[i] := by
  have ha : i < state.toArray.size := Nat.lt_of_lt_of_eq hi state.size_toArray.symm
  calc
    state.toArray[i]! = state.toArray[i]'ha := getElem!_pos state.toArray i ha
    _ = state[i] := Vector.getElem_toArray (xs := state) ha

private theorem state_read! (s : Array U64 25#usize) (i : Nat) (hi : i < 25) :
    (toState s).toArray[i]! = toWord s[i]! := by
  calc
    (toState s).toArray[i]! = (toState s)[i] := vector_read! (toState s) i hi
    _ = toWord s[i]! := toState_get s i hi

private theorem readByte_eq (s : Array U64 25#usize) (i : Nat) (hi : i < 136) :
    readByte (toState s) i =
      UInt8.ofBitVec ((s[i / 8]!.bv >>> (8 * (i % 8))).setWidth 8) := by
  have hi' : i / 8 < 25 := by omega
  unfold readByte
  rw [state_read! s (i / 8) hi']
  rfl

private theorem written_next {N : Usize} (a : Array U8 N) (i : Usize) (b : U8)
    (hi : i.val < N.val) :
    (a.set i b).val.take (i.val + 1) = a.val.take i.val ++ [b] := by
  rw [Array.set_val_eq]
  have hb : i.val < (a.val.set i.val b).length := by simpa using hi
  rw [List.take_succ_eq_append_getElem hb, List.take_set_of_le (Nat.le_refl _),
    List.getElem_set_self]

private theorem squeeze_inner_step {N : Usize} (st : shake256.Shake256) (a : Array U8 N)
    (written i : Usize) (hw : written.val < N.val) (hi : i.val < 136) :
    ∃ b w j, shake256.Shake256.finalize_into_loop0_loop0.body st a written i = ok (cont (b, w, j)) ∧
      w.val = written.val + 1 ∧ j.val = i.val + 1 ∧
      b.val.take w.val = a.val.take written.val ++ [fromByte (readByte (toState st.state) i.val)] := by
  obtain ⟨lane, el, hl⟩ := shr3 i
  obtain ⟨shift, es, hs⟩ := shift_amount i
  obtain ⟨w, ew, hW⟩ := usize_add_one written (Nat.lt_of_le_of_lt (by omega : written.val + 1 ≤ N.val) N.bv.isLt)
  obtain ⟨j, ej, hJ⟩ := usize_add_one i (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ 136) usize_capacity)
  let shifted : U64 := ⟨st.state[lane.val]!.bv >>> shift.val⟩
  let byte : U8 := UScalar.cast .U8 shifted
  refine ⟨a.set written byte, w, j, ?_, hW, hJ, ?_⟩
  · have hlt : i < shake256.RATE := by change i.val < shake256.RATE.val; rwa [rate_val]
    have hWlt : written < N := hw
    have hL : lane.val < (25#usize).val := by change lane.val < 25; omega
    have hr : st.state[lane.val]! >>> shift = ok shifted :=
      shift_right_word _ _ (by omega)
    simp only [shake256.Shake256.finalize_into_loop0_loop0.body, ite_eq_left hlt, ite_eq_left hWlt,
      el, es, ew, ej, index_ok st.state lane hL, hr, update_ok a written byte hw, lift, bind_ok, byte]
  · have eByte : byte = fromByte (readByte (toState st.state) i.val) := by
      calc
        byte = (⟨(st.state[lane.val]!.bv >>> shift.val).setWidth 8⟩ : U8) := rfl
        _ = (⟨(st.state[i.val / 8]!.bv >>> (8 * (i.val % 8))).setWidth 8⟩ : U8) :=
          congrArg₂ (fun k n => (⟨(st.state[k]!.bv >>> n).setWidth 8⟩ : U8)) hl hs
        _ = _ := (congrArg fromByte (readByte_eq st.state i.val hi)).symm
    calc
      (a.set written byte).val.take w.val = (a.set written byte).val.take (written.val + 1) :=
        congrArg (fun n => (a.set written byte).val.take n) hW
      _ = a.val.take written.val ++ [byte] := written_next a written byte hw
      _ = _ := congrArg (fun b => a.val.take written.val ++ [b]) eByte

private theorem squeeze_inner {N : Usize} (st : shake256.Shake256) (a : Array U8 N)
    (written i : Usize) (hw : written.val ≤ N.val) (hi : i.val ≤ 136) :
    ∃ b w,
      shake256.Shake256.finalize_into_loop0_loop0 st a written i = ok (st, b, w) ∧
      written.val ≤ w.val ∧ w.val ≤ N.val ∧ (w.val = N.val ∨ written.val < w.val ∨ i.val = 136) ∧
      b.val.take w.val ++ (squeezeFrom (keccakF1600 (toState st.state)) 0 (N.val - w.val)).map fromByte =
        a.val.take written.val ++ (squeezeTail (toState st.state) i.val (N.val - written.val)).map fromByte := by
  unfold shake256.Shake256.finalize_into_loop0_loop0
  by_cases hI : i.val < 136
  · by_cases hW : written.val < N.val
    · obtain ⟨b, w, j, e, hw', hj, hprefix⟩ := squeeze_inner_step st a written i hW hI
      obtain ⟨c, v, ec, hWV, hVN, hprogress, hout⟩ := squeeze_inner st b w j (by omega) (by omega)
      refine ⟨c, v, loop_next e ec, by omega, hVN, Or.inr (Or.inl (by omega)), ?_⟩
      have hsub : N.val - written.val = (N.val - w.val) + 1 := by omega
      rw [hout, hprefix, hj]
      conv_rhs => rw [hsub, squeezeTail_step _ _ _ hI]
      simp only [List.map_cons, List.append_assoc, List.singleton_append]
    · have hW' : ¬ written < N := hW
      have he : written.val = N.val := by omega
      refine ⟨a, written, loop_last (by simp [shake256.Shake256.finalize_into_loop0_loop0.body, hW']),
        Nat.le_refl _, hw, Or.inl he, ?_⟩
      simp [he, squeezeTail_zero, squeezeFrom]
  · have he : i.val = 136 := by omega
    have hI' : ¬ i < shake256.RATE := by change ¬ i.val < shake256.RATE.val; rwa [rate_val]
    refine ⟨a, written, loop_last (by simp only [shake256.Shake256.finalize_into_loop0_loop0.body,
      hI', ite_false]), Nat.le_refl _, hw, Or.inr (Or.inr he), ?_⟩
    simp only [he, squeezeTail, show (136 : Nat) = rate from rfl, ite_true]
termination_by 136 - i.val

private theorem squeeze_loop {N : Usize} (st : shake256.Shake256) (a : Array U8 N)
    (written : Usize) (hw : written.val ≤ N.val) :
    ∃ t b, shake256.Shake256.finalize_into_loop0 st a written = ok (t, b) ∧
      b.val = a.val.take written.val ++ (squeeze (toState st.state) (N.val - written.val)).map fromByte := by
  unfold shake256.Shake256.finalize_into_loop0
  by_cases hW : written.val < N.val
  · obtain ⟨b, j, ej, _, hj, hprogress, hout⟩ := squeeze_inner st a written 0#usize hw (by decide)
    have z : (0#usize).val = 0 := rfl
    have hwj : written.val < j.val := by rcases hprogress with h | h | h <;> omega
    have hWL : written < N := hW
    have hout' : b.val.take j.val ++
        (squeeze (keccakF1600 (toState st.state)) (N.val - j.val)).map fromByte =
      a.val.take written.val ++ (squeeze (toState st.state) (N.val - written.val)).map fromByte := by
      simpa only [squeeze_eq, squeezeTail, z, show ¬ (0 : Nat) = rate by decide, ite_false] using hout
    by_cases hjN : j.val < N.val
    · obtain ⟨u, eu, hu⟩ := keccak_f1600_spec st.state
      obtain ⟨t, c, ec, hc⟩ := squeeze_loop { st with state := u } b j hj
      have hjL : j < N := hjN
      have eStep : shake256.Shake256.finalize_into_loop0.body st a written =
          ok (cont ({ st with state := u }, b, j)) := by
        simp only [shake256.Shake256.finalize_into_loop0.body, ite_eq_left hWL, ej, bind_ok, uncurry,
          ite_eq_left hjL, eu]
      have hNext : c.val = b.val.take j.val ++
          (squeeze (keccakF1600 (toState st.state)) (N.val - j.val)).map fromByte :=
        hc.trans (congrArg (fun state =>
          b.val.take j.val ++ (squeeze state (N.val - j.val)).map fromByte) hu)
      exact ⟨t, c, loop_next eStep ec, hNext.trans hout'⟩
    · have hjEq : j.val = N.val := by omega
      have hjL : ¬ j < N := hjN
      have eStep : shake256.Shake256.finalize_into_loop0.body st a written = ok (cont (st, b, j)) := by
        simp only [shake256.Shake256.finalize_into_loop0.body, ite_eq_left hWL, ej, bind_ok, uncurry, ite_eq_right hjL]
      have eDone : shake256.Shake256.finalize_into_loop0.body st b j = ok (done (st, b)) := by
        simp only [shake256.Shake256.finalize_into_loop0.body, ite_eq_right hjL]
      refine ⟨st, b, loop_next eStep (loop_last eDone), ?_⟩
      have ht : b.val.take N.val = b.val := List.take_of_length_le (Array.property b).le
      simpa only [hjEq, ht, Nat.sub_self, squeeze_eq, squeezeFrom, List.map_nil, List.append_nil]
        using hout'

  · have he : written.val = N.val := by omega
    have hWL : ¬ written < N := hW
    exact ⟨st, a, loop_last (by simp only [shake256.Shake256.finalize_into_loop0.body, ite_eq_right hWL]),
      by simp only [he, List.take_of_length_le (Array.property a).le, Nat.sub_self,
        squeeze_eq, squeezeFrom, List.map_nil, List.append_nil]⟩
termination_by N.val - written.val

private theorem read_after_prefix {α : Type} [Inhabited α] (xs ys : List α) (i : Nat)
    (hl : xs.length ≤ i) (hr : i < (xs ++ ys).length) :
    (xs ++ ys)[i]! = ys[i - xs.length]! := by
  have h : i - xs.length < ys.length := by simp at hr; omega
  rw [getElem!_pos (xs ++ ys) i hr, getElem!_pos ys (i - xs.length) h,
    List.getElem_append_right hl]

private theorem map_byte_read {n : Usize} (a : Array U8 n) (i : Nat) (hi : i < n.val) :
    (a.val.map toByte)[i]! = toByte a[i]! := by
  have h : i < a.val.length := by simpa using hi
  have hm : i < (a.val.map toByte).length := by simpa using h
  rw [Array.getElem!_Nat_eq, getElem!_pos a.val i h, getElem!_pos (a.val.map toByte) i hm,
    List.getElem_map]

private theorem pad_spec (st : shake256.Shake256) (a : AbsorbState) (h : Represents st a) :
    let first := st.buf.set st.pos (st.buf[st.pos.val]! ^^^ 31#u8)
    let padded := first.set 135#usize (first[135]! ^^^ 128#u8)
    padded.val.map toByte = pad a.pending := by
  obtain ⟨_, hp, hb, hbuf⟩ := h
  let p := a.pending
  have hp' : p.length = st.pos.val := hp.symm
  have hp136 : p.length < 136 := by change st.pos.val < 136 at hb; omega
  have read0 : st.buf[st.pos.val]! = 0#u8 := by
    have he := map_byte_read st.buf st.pos.val hb
    have hread : (st.buf.val.map toByte)[st.pos.val]! = 0 := by
      rw [hbuf, read_after_prefix _ _ _ hp.ge (by simp; omega)]
      rw [show st.pos.val - a.pending.length = 0 by omega, List.getElem!_replicate 0 (by omega)]
    exact (fromByte_toByte _).symm.trans (congrArg fromByte (he.symm.trans hread))
  dsimp only
  rw [read0, show (0#u8 ^^^ 31#u8) = 31#u8 from rfl]
  let first := st.buf.set st.pos 31#u8
  let pref := p ++ [0x1f]
  have hf : first.val.map toByte = pref ++ List.replicate (136 - pref.length) 0 := by
    simpa only [first, pref, p, List.length_append, List.length_singleton, rate,
      show toByte 31#u8 = 0x1f from rfl] using
      set_next_byte st a 31#u8 hp hb hbuf
  have h135 : (135#usize).val = 135 := rfl
  change (first.set 135#usize (first[135]! ^^^ 128#u8)).val.map toByte = pad p
  rw [Array.set_val_eq, List.map_set, h135, hf]
  by_cases hlast : p.length = 135
  · have hpos : st.pos.val = 135 := hp.trans hlast
    have hRead := read_set st.buf st.pos 31#u8 135 hpos (by decide)
    have hr : 136 - pref.length = 0 := by simp [pref]; omega
    rw [show first[135]! = 31#u8 from hRead, hr]
    simp only [pad, show rate - 1 = 135 from rfl, hlast, ite_true, List.replicate_zero,
      List.append_nil, pref]
    rw [List.set_append_right _ _ hlast.le, hlast, Nat.sub_self, List.set_cons_zero]
    rfl
  · have hpre : pref.length ≤ 135 := by simp [pref]; omega
    have hRead : first[135]! = 0#u8 := by
      have he := map_byte_read first 135 (by decide)
      rw [hf, read_after_prefix _ _ _ hpre (by simp; omega),
        List.getElem!_replicate 0 (by omega)] at he
      exact (fromByte_toByte _).symm.trans (congrArg fromByte he.symm)
    have htail : 136 - pref.length = (135 - pref.length) + 1 := by omega
    rw [hRead, List.set_append_right _ _ hpre, htail, List.replicate_succ',
      List.set_append_right _ _ (by simp), List.length_replicate, Nat.sub_self, List.set_cons_zero]
    have he : 135 - pref.length = rate - p.length - 2 := by simp [pref, rate]; omega
    simp only [pad, show rate - 1 = 135 from rfl, ite_eq_right hlast, he, pref, List.append_assoc]
    rfl

/-- Finalization overwrites the output array and clears every field of the sponge. -/
theorem finalize_into_spec (N : Usize) (st : shake256.Shake256) (output : Array U8 N) (acc : List U8)
    (h : ValidSponge st acc) :
    ∃ out, shake256.Shake256.finalize_into st output = ok (empty, out) ∧
      out.val = (Curve448Math.Shake256.shake256 (acc.map toByte) N.val).map fromByte := by
  let first := st.buf.set st.pos (st.buf[st.pos.val]! ^^^ 31#u8)
  let padded := first.set 135#usize (first[135]! ^^^ 128#u8)
  let a := absorb (acc.map toByte)
  have ha : Represents st a := h
  have pad_eq := pad_spec st a ha
  obtain ⟨u, eu, _, _, hu⟩ := absorb_block_spec { st with buf := padded }
  obtain ⟨t, out, eout, hout⟩ := squeeze_loop u output 0#usize (Nat.zero_le _)
  have eLast : shake256.RATE - 1#usize = ok 135#usize := by
    rw [shake256.RATE, FieldProofs.sub_ok 136#usize 1#usize (by decide)]
    rfl
  have hpos : st.pos.val < (136#usize).val := ha.2.2.1
  refine ⟨out, ?_, ?_⟩
  · have e₁ : Array.update st.buf st.pos (st.buf[st.pos.val]! ^^^ 31#u8) = ok first :=
      update_ok st.buf st.pos _ hpos
    have e₂ : Array.update first 135#usize (first[135]! ^^^ 128#u8) = ok padded :=
      update_ok first 135#usize _ (by decide)
    simp only [shake256.Shake256.finalize_into, eLast, index_ok st.buf st.pos hpos, e₁,
      index_ok first 135#usize (by decide), show (135#usize).val = 135 from rfl, e₂,
      lift, bind_ok, uncurry, eu, eout, zeroize_spec]

  · have hstate : toState u.state = absorbBlock a.state (pad a.pending) := by
      rw [hu]
      exact congrArg₂ absorbBlock ha.1 pad_eq
    simpa only [show (0#usize).val = 0 from rfl, List.take_zero, List.nil_append, Nat.sub_zero,
      hstate, Curve448Math.Shake256.shake256, a] using hout

theorem one_shot (N : Usize) (data : Slice U8) (output : Array U8 N) :
    ∃ out, (do let st ← shake256.Shake256.new
               let st ← shake256.Shake256.update st data
               shake256.Shake256.finalize_into st output) = ok (empty, out) ∧
      out.val = (Curve448Math.Shake256.shake256 (data.val.map toByte) N.val).map fromByte := by
  obtain ⟨en, hn⟩ := new_spec
  obtain ⟨st, es, hs⟩ := update_spec empty [] data hn
  obtain ⟨out, eo, ho⟩ := finalize_into_spec N st output ([] ++ data.val) hs
  exact ⟨out, by simp only [en, es, eo, bind_ok], by simpa only [List.nil_append] using ho⟩

/-- Feed any partition of the input to the extracted update function. -/
def updateChunks (st : shake256.Shake256) : List (Slice U8) → Result shake256.Shake256
  | [] => ok st
  | data :: chunks => do
    let next ← shake256.Shake256.update st data
    updateChunks next chunks

theorem updateChunks_spec (st : shake256.Shake256) (acc : List U8) (chunks : List (Slice U8))
    (h : ValidSponge st acc) :
    ∃ t, updateChunks st chunks = ok t ∧ ValidSponge t (acc ++ chunks.flatMap Slice.val) := by
  induction chunks generalizing st acc with
  | nil => exact ⟨st, rfl, by simpa only [List.flatMap_nil, List.append_nil] using h⟩
  | cons data chunks ih =>
    obtain ⟨u, eu, hu⟩ := update_spec st acc data h
    obtain ⟨t, et, ht⟩ := ih u (acc ++ data.val) hu
    exact ⟨t, by simp only [updateChunks, eu, et, bind_ok],
      by simpa only [List.flatMap_cons, List.append_assoc] using ht⟩

theorem streaming_equivalence (N : Usize) (chunks : List (Slice U8)) (output : Array U8 N) :
    ∃ out, (do let st ← shake256.Shake256.new
               let st ← updateChunks st chunks
               shake256.Shake256.finalize_into st output) = ok (empty, out) ∧
      out.val = (Curve448Math.Shake256.shake256 ((chunks.flatMap Slice.val).map toByte) N.val).map fromByte := by
  obtain ⟨en, hn⟩ := new_spec
  obtain ⟨st, es, hs⟩ := updateChunks_spec empty [] chunks hn
  obtain ⟨out, eo, ho⟩ := finalize_into_spec N st output _ hs
  exact ⟨out, by simp only [en, es, eo, bind_ok], by simpa only [List.nil_append] using ho⟩

end Curve448Core.Shake256Proofs
