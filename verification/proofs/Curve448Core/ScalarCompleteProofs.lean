import Curve448Core.ScalarProofs
import Curve448Math.PrimeQ

/-! Refinement theorems for the extracted scalar encoding, comparison, selection, and inversion. -/

open Aeneas Aeneas.Std Result ControlFlow WP curve448

namespace Curve448Core.ScalarCompleteProofs

open ScalarProofs (ValidRust toNatRust wideToNatRust rust_scalar_add_spec rust_scalar_mul_spec
  rust_scalar_reduce_wide_spec rust_scalar_sub_spec)

set_option exponentiation.threshold 1024
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000

local notation "radix" => (18446744073709551616 : Nat)
private abbrev order := Curve448Math.q

def digits (base : Nat) (digit : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => digits base digit n + base ^ n * digit n

private abbrev word {N : Usize} (a : Std.Array U64 N) (i : Nat) : Nat :=
  a.val[i]!.val

abbrev byte {N : Usize} (a : Std.Array U8 N) (i : Nat) : Nat :=
  a.val[i]!.val

/-- Interpret the Rust array as an unsigned little-endian byte string. -/
def bytesToNat {N : Usize} (bs : Std.Array U8 N) : Nat := digits 256 (byte bs) N.val

private theorem digits_congr {b n : Nat} {f g : Nat → Nat}
    (h : ∀ k < n, f k = g k) : digits b f n = digits b g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, digits, ih (fun k hk => h k (by omega)), h n (by omega)]

private theorem digits_split (b : Nat) (f : Nat → Nat) (m n : Nat) :
    digits b f (m + n) = digits b f m + b ^ m * digits b (fun k => f (m + k)) n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    change digits b f (m + n) + b ^ (m + n) * f (m + n) = _
    rw [ih, Nat.pow_add, digits]
    ring

private theorem digits_lt {b : Nat} (hb : 0 < b) {f : Nat → Nat} {n : Nat}
    (h : ∀ k < n, f k < b) : digits b f n < b ^ n := by
  induction n with
  | zero => simp [digits]
  | succ n ih =>
    have hlo := ih (fun k hk => h k (by omega))
    have hm := Nat.mul_le_mul_left (b ^ n) (Nat.le_sub_one_of_lt (h n (by omega)))
    have he : b ^ n * (b - 1) + b ^ n = b ^ n * b := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    rw [digits, pow_succ]
    omega

private theorem word_lt (x : U64) : x.val < radix := by
  have := U64.le_max x
  omega

private theorem read_eq {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (h : i.val < N.val) : a.index_usize i = ok a.val[i.val]! := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.index_usize, List.getElem?_eq_getElem hi, getElem!_pos a.val i.val hi]

private theorem update_eq {T : Type} {N : Usize} (a : Std.Array T N) (i : Usize)
    (x : T) (h : i.val < N.val) : a.update i x = ok (a.set i x) := by
  have hi : i.val < a.val.length := by simpa using h
  simp [Std.Array.update, Std.Array.set, List.getElem?_eq_getElem hi]

private theorem set_at {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (x : T) (h : i.val < N.val) : (a.set i x).val[i.val]! = x := by
  simpa only [Std.Array.getElem!_Nat_eq] using
    Std.Array.getElem!_Nat_set_eq a i i.val x ⟨rfl, by simpa using h⟩

private theorem set_other {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N)
    (i : Usize) (x : T) {j : Nat} (h : i.val ≠ j) :
    (a.set i x).val[j]! = a.val[j]! := by
  simpa only [Std.Array.getElem!_Nat_eq] using Std.Array.getElem!_Nat_set_ne a i j x h

private theorem repeat_at {T : Type} [Inhabited T] {N : Usize} (x : T)
    (i : Nat) (hi : i < N.val) : (Std.Array.repeat N x).val[i]! = x := by
  have h : i < (List.replicate N.val x).length := by simpa using hi
  rw [Std.Array.repeat_val, getElem!_pos (List.replicate N.val x) i h, List.getElem_replicate]

private theorem array_ext {T : Type} [Inhabited T] {N : Usize} {a b : Std.Array T N}
    (h : ∀ k < N.val, a.val[k]! = b.val[k]!) : a = b := by
  apply Std.Array.ext
  apply List.ext_getElem
  · simp
  · intro k ha hb
    rw [← getElem!_pos a.val k ha, ← getElem!_pos b.val k hb]
    exact h k (by simpa using ha)

private theorem spec_exists {T : Type} {m : Result T} {p : T → Prop}
    (h : spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

private theorem usize_lt (i j : Usize) : i < j ↔ i.val < j.val := Iff.rfl

private theorem small_usize : 1024 ≤ Usize.max := by
  cases System.Platform.numBits_eq <;> simp_all [Usize.max, Usize.numBits]

private theorem next_index (i : Usize) (h : i.val < 1024) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 :=
  spec_exists (Usize.add_spec (by have := small_usize; change i.val + 1 ≤ Usize.max; omega))

private theorem word_offset (i : Usize) (h : i.val < 15) :
    ∃ j, 8#usize * i = ok j ∧ j.val = 8 * i.val :=
  spec_exists (Usize.mul_spec (by have := small_usize; change 8 * i.val ≤ Usize.max; omega))

private theorem add_offset (j k : Usize) (h : j.val + k.val ≤ 1024) :
    ∃ m, j + k = ok m ∧ m.val = j.val + k.val :=
  spec_exists (Usize.add_spec (h.trans small_usize))

private theorem zero_value : toNatRust (Std.Array.repeat 7#usize 0#u64) = 0 := by decide

private theorem q_value : toNatRust scalar.Q = order := by
  rw [scalar.Q]
  decide

private theorem zero_result : scalar.Scalar.ZERO = ok (Std.Array.repeat 7#usize 0#u64) := by
  rw [scalar.Scalar.ZERO]
  rfl

private theorem one_result : scalar.Scalar.ONE =
    ok (Std.Array.make 7#usize [1#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64, 0#u64]) := by
  rw [scalar.Scalar.ONE]
  rfl

theorem rust_scalar_add_trait_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, Shared0Scalar.Insts.CoreOpsArithAddScalarScalar.add a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a + toNatRust b) % Curve448Math.q :=
  rust_scalar_add_spec ha hb

theorem rust_scalar_sub_trait_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.Insts.CoreOpsArithSubShared0ScalarScalar.sub a b = ok r ∧ ValidRust r ∧
      (toNatRust r + toNatRust b) % Curve448Math.q = toNatRust a % Curve448Math.q :=
  rust_scalar_sub_spec ha hb

theorem rust_scalar_mul_trait_spec {a b : scalar.Scalar} (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, scalar.Scalar.Insts.CoreOpsArithMulShared0ScalarScalar.mul a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a * toNatRust b) % Curve448Math.q :=
  rust_scalar_mul_spec ha hb

theorem rust_scalar_mul_ref_trait_spec {a b : scalar.Scalar}
    (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, Shared1Scalar.Insts.CoreOpsArithMulShared0ScalarScalar.mul a b = ok r ∧ ValidRust r ∧
      toNatRust r = (toNatRust a * toNatRust b) % Curve448Math.q :=
  rust_scalar_mul_spec ha hb

private theorem zeroize_elements {n : Nat} (xs : Aeneas.Data.ListN.ListN U64 n) :
    ∃ ys, zeroize.Zeroize.arrayElements (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes)
      xs = ok ys ∧ ys.toList = List.replicate n 0#u64 := by
  induction xs with
  | nil => exact ⟨.nil, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨ys, he, hv⟩ := ih
    refine ⟨.cons 0#u64 ys, ?_, ?_⟩
    · simp only [zeroize.Zeroize.arrayElements, zeroize.Zeroize.Blanket.zeroize, he, bind_ok]
      rfl
    · simp only [Aeneas.Data.ListN.ListN.toList, hv, List.replicate_succ]

theorem rust_scalar_zeroize_spec (a : scalar.Scalar) :
    ∃ r, scalar.Scalar.Insts.ZeroizeZeroize.zeroize a = ok r ∧ ValidRust r ∧ toNatRust r = 0 := by
  obtain ⟨ys, he, hv⟩ := zeroize_elements a.list
  have hr : (⟨ys⟩ : scalar.Scalar) = Std.Array.repeat 7#usize 0#u64 := by
    apply Std.Array.ext
    rw [Std.Array.repeat_val]
    exact hv
  refine ⟨Std.Array.repeat 7#usize 0#u64, ?_, ?_, zero_value⟩
  · simp only [scalar.Scalar.Insts.ZeroizeZeroize.zeroize,
      Array.Insts.ZeroizeZeroize.zeroize, he, bind_ok, hr]
  · rw [ValidRust, zero_value]
    exact Curve448Math.q_pos

def decodeBytes : List U8 → Nat
  | [] => 0
  | x :: xs => x.val + 256 * decodeBytes xs

private theorem fromLEBytes_nat (xs : List U8) :
    (BitVec.fromLEBytes (xs.map U8.bv)).toNat = decodeBytes xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    let w := BitVec.fromLEBytes (xs.map U8.bv)
    have hw : w.toNat <<< 8 < 2 ^ (8 * (List.map U8.bv (x :: xs)).length) := by
      simp only [List.map_cons, List.length_cons, Nat.mul_succ, pow_add, Nat.shiftLeft_eq]
      exact Nat.mul_lt_mul_of_pos_right w.isLt (by decide : 0 < 2 ^ 8)
    have hx : x.val < 2 ^ 8 := x.bv.isLt
    change ((x.bv.setWidth _ ||| (w.setWidth _ <<< 8)) : BitVec
      (8 * (List.map U8.bv (x :: xs)).length)).toNat = _
    have hxw : 8 ≤ 8 * (x.bv :: List.map U8.bv xs).length := by simp
    have hww : 8 * (List.map U8.bv xs).length ≤ 8 * (x.bv :: List.map U8.bv xs).length := by
      simp
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth_of_le hxw,
      BitVec.toNat_setWidth_of_le hww, Nat.mod_eq_of_lt hw]
    change x.val ||| (w.toNat <<< 8) = _
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
    change w.toNat * 256 + x.val = x.val + 256 * decodeBytes xs
    rw [show w.toNat = decodeBytes xs from ih]
    ring

private theorem digits_cons (x : U8) (xs : List U8) :
    digits 256 (fun k => (x :: xs)[k]!.val) (xs.length + 1) =
      x.val + 256 * digits 256 (fun k => xs[k]!.val) xs.length := by
  rw [show xs.length + 1 = 1 + xs.length by omega, digits_split]
  have hd : digits 256 (fun k => (x :: xs)[k]!.val) 1 = x.val := by
    simp only [digits, List.getElem!_cons_zero, pow_zero, one_mul, zero_add]
  rw [hd, pow_one]
  congr 1
  exact congrArg (256 * ·) (digits_congr (fun k _ => by rw [Nat.add_comm 1, List.getElem!_cons_succ]))

theorem decodeBytes_digits (xs : List U8) :
    decodeBytes xs = digits 256 (fun k => xs[k]!.val) xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [decodeBytes, ih, List.length_cons, digits_cons]

private theorem to_le_bytes_value (x : U64) :
    bytesToNat (core.num.U64.to_le_bytes x) = x.val := by
  let a := core.num.U64.to_le_bytes x
  have hmap : a.val.map U8.bv = x.bv.toLEBytes := by
    simp only [a, core.num.U64.to_le_bytes, Std.Array.from_val, List.map_map]
    rw [show U8.bv ∘ UScalar.mk = id from rfl, List.map_id]
  have h := fromLEBytes_nat a.val
  rw [hmap, decodeBytes_digits, Std.Array.property] at h
  change digits 256 (byte a) (8#usize).val = x.val
  rw [← h]
  have hb := congrArg BitVec.toNat (BitVec.fromLEBytes_toLEBytes (by decide) x.bv)
  simpa only [BitVec.toNat_cast, UScalar.val] using hb

private def chunk {N : Usize} (bs : Std.Array U8 N) (i : Nat) : Std.Array U8 8#usize :=
  Std.Array.make 8#usize
    [bs.val[8 * i]!, bs.val[8 * i + 1]!, bs.val[8 * i + 2]!, bs.val[8 * i + 3]!,
     bs.val[8 * i + 4]!, bs.val[8 * i + 5]!, bs.val[8 * i + 6]!, bs.val[8 * i + 7]!]

private theorem chunk_value {N : Usize} (bs : Std.Array U8 N) (i : Nat) :
    (core.num.U64.from_le_bytes (chunk bs i)).val =
      digits 256 (fun k => byte bs (8 * i + k)) 8 := by
  simp only [core.num.U64.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_nat,
    decodeBytes_digits, Std.Array.property]
  rfl

private theorem digits_group (f : Nat → Nat) (n : Nat) :
    digits radix (fun i => digits 256 (fun k => f (8 * i + k)) 8) n =
      digits 256 f (8 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [digits, ih, Nat.mul_succ, digits_split]
    rw [show radix = 256 ^ 8 from rfl, ← pow_mul]

private theorem to_bytes_word_spec (bs : Std.Array U8 56#usize) (i : Usize)
    (hi : i.val < 7) (w : Std.Array U8 8#usize) :
    scalar.Scalar.to_bytes_loop0_loop0 bs i w 0#usize ⦃ r =>
      (∀ k < 8 * i.val, r.val[k]! = bs.val[k]!) ∧
      (∀ k < 8, r.val[8 * i.val + k]! = w.val[k]!) ⦄ := by
  unfold scalar.Scalar.to_bytes_loop0_loop0
  apply loop.spec_decr_nat (fun (_, j) => 8 - j.val)
    (fun (p, j) => j.val ≤ 8 ∧
      (∀ k < 8 * i.val, p.val[k]! = bs.val[k]!) ∧
      (∀ k < j.val, p.val[8 * i.val + k]! = w.val[k]!))
  · rintro ⟨p, j⟩ ⟨hj, hl, hw⟩
    by_cases hj' : j.val < 8
    · obtain ⟨off, hoff, hoffv⟩ := word_offset i (by omega)
      obtain ⟨pos, hpos, hposv⟩ := add_offset off j (by omega)
      obtain ⟨next, hn, hnv⟩ := next_index j (by omega)
      have hwrite : pos.val < (56#usize).val := by change pos.val < 56; omega
      simp +zetaHave only [scalar.Scalar.to_bytes_loop0_loop0.body, usize_lt,
        show (8#usize).val = 8 from rfl, hj', ite_true, read_eq w j hj', hoff, hpos,
        update_eq p pos _ hwrite, hn, bind_ok, spec_ok]
      refine ⟨⟨by omega, fun k hk => ?_, fun k hk => ?_⟩, ?_⟩
      · rw [set_other p pos _ (by omega), hl k hk]
      · by_cases h : k = j.val
        · have he : 8 * i.val + k = pos.val := by omega
          rw [he, set_at p pos _ hwrite, h]
        · rw [set_other p pos _ (by omega), hw k (by omega)]
      · omega
    · simp only [scalar.Scalar.to_bytes_loop0_loop0.body, usize_lt,
        show (8#usize).val = 8 from rfl, hj', ite_false, spec_ok]
      exact ⟨hl, fun k hk => hw k (by omega)⟩
  · exact ⟨by decide, fun _ _ => rfl, fun k hk => (Nat.not_lt_zero k hk).elim⟩

/-- The extracted serializer writes the full little-endian encoding of the limbs. -/
theorem rust_scalar_to_bytes_spec (a : scalar.Scalar) :
    ∃ bs, scalar.Scalar.to_bytes a = ok bs ∧ bytesToNat bs = toNatRust a := by
  apply spec_exists
  unfold scalar.Scalar.to_bytes scalar.Scalar.to_bytes_loop0
  apply loop.spec_decr_nat (fun (_, _, i) => 7 - i.val)
    (fun (s, p, i) => s = a ∧ i.val ≤ 7 ∧
      digits 256 (byte p) (8 * i.val) = digits radix (word a) i.val)
  · rintro ⟨s, p, i⟩ ⟨he, hi, hp⟩
    subst s
    by_cases h : i.val < 7
    · obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let w := core.num.U64.to_le_bytes a.val[i.val]!
      obtain ⟨bs, hbs, hlo, hword⟩ := spec_exists (to_bytes_word_spec p i h w)
      simp +zetaHave only [scalar.Scalar.to_bytes_loop0.body, usize_lt,
        show (7#usize).val = 7 from rfl, h, ite_true, read_eq a i h, lift, bind_ok]
      change spec (Std.bind (scalar.Scalar.to_bytes_loop0_loop0 p i w 0#usize)
        (fun p' => Std.bind (i + 1#usize) (fun i' => ok (cont (a, p', i'))))) _
      rw [hbs, bind_ok, hn, bind_ok, spec_ok]
      refine ⟨⟨rfl, by change next.val ≤ 7; omega, ?_⟩, ?_⟩
      · change digits 256 (byte bs) (8 * next.val) = digits radix (word a) next.val
        rw [hnv, Nat.mul_succ, digits_split]
        have he : digits 256 (byte bs) (8 * i.val) = digits 256 (byte p) (8 * i.val) :=
          digits_congr (fun k hk => congrArg UScalar.val (hlo k hk))
        rw [he, hp]
        have hchunk : digits 256 (fun k => byte bs (8 * i.val + k)) 8 = bytesToNat w :=
          digits_congr (fun k hk => congrArg UScalar.val (hword k hk))
        rw [hchunk, to_le_bytes_value]
        exact congrArg (fun weight => digits radix (word a) i.val + weight * word a i.val)
          (pow_mul 256 8 i.val)
      · change 7 - next.val < 7 - i.val
        omega
    · have he : i.val = 7 := by omega
      simp only [scalar.Scalar.to_bytes_loop0.body, usize_lt,
        show (7#usize).val = 7 from rfl, h, ite_false, spec_ok]
      rw [he] at hp
      exact hp
  · exact ⟨rfl, by decide, rfl⟩


private theorem read_chunk_byte {N : Usize} (bs : Std.Array U8 N)
    (i : Usize) (hbytes : 8 * (i.val + 1) ≤ N.val)
    (off : Usize) (hoff : off.val = 8 * i.val) (k : Usize) (hk : k.val < 8)
    (hi : i.val < 15) {T : Type} (next : U8 → Result T) :
    (do
      let j ← off + k
      let x ← bs.index_usize j
      next x) = next bs.val[8 * i.val + k.val]! := by
  obtain ⟨j, hj, hjv⟩ := add_offset off k (by omega)
  rw [hj, bind_ok, read_eq bs j (by omega), bind_ok, hjv, hoff]

private theorem unpack_spec {N B : Usize} (words : Usize) (bs : Std.Array U8 B)
    (hw : words.val ≤ N.val) (hmax : words.val ≤ 15) (hbytes : 8 * words.val ≤ B.val) :
    scalar.unpack N words bs ⦃ r =>
      digits radix (word r) words.val = digits 256 (byte bs) (8 * words.val) ∧
      (∀ k, words.val ≤ k → k < N.val → r.val[k]! = 0#u64) ⦄ := by
  unfold scalar.unpack scalar.unpack_loop
  apply loop.spec_decr_nat (fun (_, i) => words.val - i.val)
    (fun (p, i) => i.val ≤ words.val ∧
      (∀ k < i.val, word p k = (core.num.U64.from_le_bytes (chunk bs k)).val) ∧
      (∀ k, i.val ≤ k → k < N.val → p.val[k]! = 0#u64))
  · rintro ⟨p, i⟩ ⟨hi, hlo, hhi⟩
    by_cases h : i.val < words.val
    · have hib : 8 * (i.val + 1) ≤ B.val := by omega
      have himax : i.val < 15 := by omega
      have hin : i.val < N.val := by omega
      obtain ⟨off, hoff, hoffv⟩ := word_offset i himax
      obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let x := core.num.U64.from_le_bytes (chunk bs i.val)
      have rd (k : Usize) (hk : k.val < 8) {T : Type} (f : U8 → Result T) :=
        read_chunk_byte bs i hib off hoffv k hk himax f
      simp +zetaHave only [scalar.unpack_loop.body, usize_lt, h, ite_true, hoff, bind_ok,
        read_eq bs off (by omega : off.val < B.val),
        rd 1#usize (by decide), rd 2#usize (by decide), rd 3#usize (by decide),
        rd 4#usize (by decide), rd 5#usize (by decide), rd 6#usize (by decide),
        rd 7#usize (by decide), hoffv, lift]
      change spec (Std.bind (p.update i x) (fun p' =>
        Std.bind (i + 1#usize) (fun i' => ok (cont (p', i'))))) _
      rw [update_eq p i x hin, bind_ok, hn, bind_ok, spec_ok]
      refine ⟨⟨by change next.val ≤ words.val; omega, ?_, ?_⟩, ?_⟩
      · intro k hk
        change k < next.val at hk
        by_cases he : i.val = k
        · subst k
          exact congrArg UScalar.val (set_at p i x hin)
        · exact (congrArg UScalar.val (set_other p i x he)).trans (hlo k (by omega))
      · intro k hk hkn
        change next.val ≤ k at hk
        rw [set_other p i x (by omega), hhi k (by omega) hkn]
      · change words.val - next.val < words.val - i.val
        omega
    · simp only [scalar.unpack_loop.body, usize_lt, h, ite_false, spec_ok]
      have he : i.val = words.val := by omega
      rw [he] at hlo hhi
      refine ⟨?_, hhi⟩
      rw [← digits_group]
      exact digits_congr (fun k hk => (hlo k hk).trans (chunk_value bs k))
  · exact ⟨Nat.zero_le _, fun k hk => (Nat.not_lt_zero k hk).elim, fun k _ hk => repeat_at _ k hk⟩

private theorem unpacked_wide_value (a : Std.Array U64 15#usize) (n : Nat) (hn : n ≤ 15)
    (h : ∀ k, n ≤ k → k < 15 → a.val[k]! = 0#u64) :
    wideToNatRust a = digits radix (word a) n := by
  change digits radix (word a) 15 = _
  have hs := digits_split radix (word a) n (15 - n)
  rw [show n + (15 - n) = 15 by omega] at hs
  rw [hs]
  have hz : ∀ m ≤ 15 - n, digits radix (fun k => word a (n + k)) m = 0 := by
    intro m
    induction m with
    | zero => intro; rfl
    | succ m ih =>
      intro hm
      have hw : word a (n + m) = 0 :=
        congrArg UScalar.val (h (n + m) (by omega) (by omega))
      rw [digits, ih (by omega), hw, mul_zero, add_zero]
  rw [hz _ (by omega), mul_zero, add_zero]

theorem rust_scalar_from_bytes_mod_order_spec (bs : Std.Array U8 56#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % Curve448Math.q := by
  obtain ⟨a, ha, hv, hz⟩ := spec_exists
    (unpack_spec (N := 15#usize) 7#usize bs (by decide) (by decide) (by decide))
  have htop : a.val[14]!.val < 2 ^ 16 := by rw [hz 14 (by decide) (by decide)]; decide
  obtain ⟨r, hr, hvalid, hmod⟩ := rust_scalar_reduce_wide_spec a htop
  refine ⟨r, ?_, hvalid, ?_⟩
  · simpa only [scalar.Scalar.from_bytes_mod_order, ha, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok] using hr
  · rw [hmod, unpacked_wide_value a 7 (by decide) hz]
    exact congrArg (· % order) hv

theorem rust_scalar_from_bytes_mod_order_wide_spec (bs : Std.Array U8 112#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order_wide bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % Curve448Math.q := by
  obtain ⟨a, ha, hv, hz⟩ := spec_exists
    (unpack_spec (N := 15#usize) 14#usize bs (by decide) (by decide) (by decide))
  have htop : a.val[14]!.val < 2 ^ 16 := by rw [hz 14 (by decide) (by decide)]; decide
  obtain ⟨r, hr, hvalid, hmod⟩ := rust_scalar_reduce_wide_spec a htop
  refine ⟨r, ?_, hvalid, ?_⟩
  · simpa only [scalar.Scalar.from_bytes_mod_order_wide, ha, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok] using hr
  · rw [hmod, unpacked_wide_value a 14 (by decide) hz]
    exact congrArg (· % order) hv

theorem rust_scalar_from_bytes_mod_order_114_spec (bs : Std.Array U8 114#usize) :
    ∃ r, scalar.Scalar.from_bytes_mod_order_114 bs = ok r ∧ ValidRust r ∧
      toNatRust r = bytesToNat bs % Curve448Math.q := by
  obtain ⟨a, ha, hv, _⟩ := spec_exists
    (unpack_spec (N := 15#usize) 14#usize bs (by decide) (by decide) (by decide))
  let top := core.num.U16.from_le_bytes (Std.Array.make 2#usize [bs.val[112]!, bs.val[113]!])
  let x := core.convert.num.FromU64U16.from top
  let w := a.set 14#usize x
  have hx : x.val = top.val := core.convert.num.FromU64U16.from_val_eq top
  have htop : w.val[14]!.val < 2 ^ 16 := by
    rw [show w.val[14]! = x from set_at a 14#usize x (by decide), hx]
    exact top.bv.isLt
  obtain ⟨r, hr, hvalid, hmod⟩ := rust_scalar_reduce_wide_spec w htop
  refine ⟨r, ?_, hvalid, ?_⟩
  · simp only [scalar.Scalar.from_bytes_mod_order_114, ha, zeroize.Zeroizing.new,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_ok, lift,
      read_eq bs 112#usize (by decide), read_eq bs 113#usize (by decide)]
    change (do let v ← a.update 14#usize x; scalar.reduce_wide v) = _
    rw [update_eq a 14#usize x (by decide), bind_tc_ok]
    exact hr
  · have hp : digits radix (word w) 14 = digits radix (word a) 14 :=
      digits_congr (fun k hk => congrArg UScalar.val
        (set_other a 14#usize x (Nat.ne_of_gt hk)))
    have ht : top.val = byte bs 112 + 256 * byte bs 113 := by
      simp only [top, core.num.U16.from_le_bytes, UScalar.val, BitVec.toNat_cast, fromLEBytes_nat]
      rfl
    have hbyte : bytesToNat bs = digits 256 (byte bs) 112 +
        256 ^ 112 * (byte bs 112 + 256 * byte bs 113) := by
      have hs := digits_split 256 (byte bs) 112 2
      change digits 256 (byte bs) (112 + 2) = _
      rw [hs]
      simp only [digits, pow_zero, pow_one, zero_add, one_mul, Nat.reduceAdd]
    have hword : wideToNatRust w = digits radix (word a) 14 +
        radix ^ 14 * (byte bs 112 + 256 * byte bs 113) := by
      change digits radix (word w) 15 = _
      change digits radix (word w) 14 + radix ^ 14 * word w 14 = _
      have hwx : word w 14 = x.val :=
        congrArg UScalar.val (set_at a 14#usize x (by decide))
      rw [hp, hwx, hx, ht]
    have he : digits radix (word a) 14 = digits 256 (byte bs) 112 := hv
    rw [hmod, hword, hbyte, he, show radix ^ 14 = 256 ^ 112 by decide]

private theorem limb_borrow (a b : U64) (borrow : Bool) :
    let d := core.num.U64.overflowing_sub a b
    let r := core.num.U64.overflowing_sub d.1 (core.convert.num.FromU64Bool.from borrow)
    (d.2 || r.2) = true ↔ a.val < b.val ∨ (a.val = b.val ∧ borrow = true) := by
  let d := core.num.U64.overflowing_sub a b
  let c := core.convert.num.FromU64Bool.from borrow
  let r := core.num.U64.overflowing_sub d.1 c
  change (d.2 || r.2) = true ↔ _
  have hd := core.num.U64.overflowing_sub_eq a b
  have hr := core.num.U64.overflowing_sub_eq d.1 c
  change (if a.val < b.val then d.1.val + b.val = a.val + UScalar.size .U64 ∧ d.2 = true
    else d.1.val = a.val - b.val ∧ d.2 = false) at hd
  change (if d.1.val < c.val then r.1.val + c.val = d.1.val + UScalar.size .U64 ∧ r.2 = true
    else r.1.val = d.1.val - c.val ∧ r.2 = false) at hr
  have hc : c.val = borrow.toNat := by cases borrow <;> rfl
  by_cases h : a.val < b.val
  · rw [ite_eq_left h] at hd
    simp [h, hd.2]
  · rw [ite_eq_right h] at hd
    simp only [hd.2, Bool.false_or, h, false_or]
    split at hr <;> rename_i hcarry <;> rw [hr.2, hc, hd.1] at *
    all_goals cases borrow <;> simp_all
    all_goals omega

private theorem digits_lt_succ {f g : Nat → Nat} {n : Nat}
    (hf : digits radix f n < radix ^ n) (hg : digits radix g n < radix ^ n) :
    digits radix f (n + 1) < digits radix g (n + 1) ↔
      f n < g n ∨ (f n = g n ∧ digits radix f n < digits radix g n) := by
  rw [digits, digits]
  rcases lt_trichotomy (f n) (g n) with h | h | h
  · have hm := Nat.mul_le_mul_left (radix ^ n) (show f n + 1 ≤ g n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · rw [h]
    omega
  · have hm := Nat.mul_le_mul_left (radix ^ n) (show g n + 1 ≤ f n by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

private theorem sub_limbs_flag (a b : scalar.Scalar) :
    ∃ d, scalar.sub_limbs a b =
      ok (d, if toNatRust a < toNatRust b then 1#u8 else 0#u8) := by
  have hloop : scalar.sub_limbs_loop a b false (Std.Array.repeat 7#usize 0#u64) 0#usize
      ⦃ r => r.1 = true ↔ toNatRust a < toNatRust b ⦄ := by
    unfold scalar.sub_limbs_loop
    apply loop.spec_decr_nat (fun (_, _, i) => 7 - i.val)
      (fun (c, _, i) => i.val ≤ 7 ∧
        (c = true ↔ digits radix (word a) i.val < digits radix (word b) i.val))
    · rintro ⟨borrow, p, i⟩ ⟨hi, hc⟩
      by_cases h : i.val < 7
      · obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
        let d := core.num.U64.overflowing_sub a.val[i.val]! b.val[i.val]!
        let r := core.num.U64.overflowing_sub d.1 (core.convert.num.FromU64Bool.from borrow)
        simp +zetaHave only [scalar.sub_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
          h, ite_true, read_eq a i h, read_eq b i h, bind_ok, lift]
        change spec (Std.bind (p.update i r.1) (fun p' =>
          Std.bind (i + 1#usize) (fun i' => ok (cont (d.2 || r.2, p', i'))))) _
        rw [update_eq p i r.1 h, bind_ok, hn, bind_ok, spec_ok]
        refine ⟨⟨by change next.val ≤ 7; omega, ?_⟩, ?_⟩
        · have hl := limb_borrow a.val[i.val]! b.val[i.val]! borrow
          change ((d.2 || r.2) = true ↔ _) at hl
          change (d.2 || r.2) = true ↔ digits radix (word a) next.val < digits radix (word b) next.val
          rw [hnv, digits_lt_succ (digits_lt (by decide) (fun _ _ => word_lt _))
            (digits_lt (by decide) (fun _ _ => word_lt _)), hl, hc]
        · change 7 - next.val < 7 - i.val
          omega
      · simp only [scalar.sub_limbs_loop.body, usize_lt, show (7#usize).val = 7 from rfl,
          h, ite_false, spec_ok]
        rw [show i.val = 7 by omega] at hc
        exact hc
    · exact ⟨by decide, by change (false = true ↔ 0 < 0); decide⟩
  obtain ⟨⟨borrow, d⟩, he, hb⟩ := spec_exists hloop
  refine ⟨d, ?_⟩
  simp only [scalar.sub_limbs, he, bind_ok]
  change (do
    let c ← lift (core.convert.num.FromU8Bool.from borrow)
    let c' ← subtle.Choice.Insts.CoreConvertFromU8.from c
    ok (d, c')) = _
  simp only [lift, subtle.Choice.Insts.CoreConvertFromU8.from, bind_tc_ok]
  cases borrow
  · have h : ¬ toNatRust a < toNatRust b := fun h => Bool.false_ne_true (hb.mpr h)
    rw [ite_eq_right h]
    rfl
  · rw [ite_eq_left (hb.mp rfl)]
    rfl

private theorem mask_canonical (a : scalar.Scalar) (valid : Bool) :
    scalar.Scalar.from_canonical_bytes_loop a (if valid then 1#u8 else 0#u8) 0#usize
      ⦃ r => r = if valid then a else Std.Array.repeat 7#usize 0#u64 ⦄ := by
  unfold scalar.Scalar.from_canonical_bytes_loop
  apply loop.spec_decr_nat (fun (_, i) => 7 - i.val)
    (fun (p, i) => i.val ≤ 7 ∧
      (∀ k < i.val, p.val[k]! = if valid then a.val[k]! else 0#u64) ∧
      (∀ k, i.val ≤ k → k < 7 → p.val[k]! = a.val[k]!))
  · rintro ⟨p, i⟩ ⟨hi, hlo, hhi⟩
    by_cases h : i.val < 7
    · obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let x := if valid then a.val[i.val]! else 0#u64
      have hsel : U64.Insts.SubtleConditionallySelectable.conditional_select 0#u64
          p.val[i.val]! (if valid then 1#u8 else 0#u8) = ok x := by
        rw [hhi _ (Nat.le_refl _) h]
        cases valid <;> rfl
      simp +zetaHave only [scalar.Scalar.from_canonical_bytes_loop.body, usize_lt,
        show (7#usize).val = 7 from rfl, h, ite_true, read_eq p i h, bind_ok, hsel,
        update_eq p i x h, hn, spec_ok]
      refine ⟨⟨by omega, ?_, ?_⟩, ?_⟩
      · intro k hk
        change k < next.val at hk
        by_cases he : i.val = k
        · subst k
          exact set_at p i x h
        · rw [set_other p i x he, hlo k (by omega)]
      · intro k hk hbound
        change next.val ≤ k at hk
        rw [set_other p i x (by omega), hhi k (by omega) hbound]
      · omega
    · simp only [scalar.Scalar.from_canonical_bytes_loop.body, usize_lt,
        show (7#usize).val = 7 from rfl, h, ite_false, spec_ok]
      apply array_ext
      intro k hk
      change k < 7 at hk
      rw [hlo k (by omega)]
      cases valid
      · exact (repeat_at (N := 7#usize) 0#u64 k hk).symm
      · rfl
  · exact ⟨by decide, fun k hk => (Nat.not_lt_zero k hk).elim, fun _ _ _ => rfl⟩

theorem rust_scalar_from_canonical_bytes_spec (bs : Std.Array U8 56#usize) :
    ∃ opt, scalar.Scalar.from_canonical_bytes bs = ok opt ∧
      (opt.flag = 1#u8 ↔ bytesToNat bs < Curve448Math.q) ∧ ValidRust opt.value ∧
      (bytesToNat bs < Curve448Math.q → toNatRust opt.value = bytesToNat bs) ∧
      (Curve448Math.q ≤ bytesToNat bs → toNatRust opt.value = 0) ∧
      (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  obtain ⟨a, ha, hv, _⟩ := spec_exists
    (unpack_spec (N := 7#usize) 7#usize bs (by decide) (by decide) (by decide))
  have hva : toNatRust a = bytesToNat bs := hv
  obtain ⟨d, hd⟩ := sub_limbs_flag a scalar.Q
  rw [q_value, hva] at hd
  by_cases h : bytesToNat bs < Curve448Math.q
  · rw [ite_eq_left h] at hd
    obtain ⟨r, hr, he⟩ := spec_exists (mask_canonical a true)
    change r = a at he
    subst r
    have hm : scalar.Scalar.from_canonical_bytes_loop a 1#u8 0#usize = ok a := hr
    refine ⟨⟨a, 1#u8⟩, ?_, by simp only [h], ?_, fun _ => hva, ?_, Or.inr rfl⟩
    · simp only [scalar.Scalar.from_canonical_bytes, ha, bind_ok, hd]
      change (do
        let v ← scalar.Scalar.from_canonical_bytes_loop a 1#u8 0#usize
        subtle.CtOption.new v 1#u8) = _
      rw [hm, bind_tc_ok]
      rfl
    · change toNatRust a < Curve448Math.q
      rw [hva]
      exact h
    · exact fun hn => (Nat.not_lt_of_ge hn h).elim
  · rw [ite_eq_right h] at hd
    obtain ⟨r, hr, he⟩ := spec_exists (mask_canonical a false)
    change r = Std.Array.repeat 7#usize 0#u64 at he
    have hm : scalar.Scalar.from_canonical_bytes_loop a 0#u8 0#usize = ok r := hr
    have hz : toNatRust r = 0 := he ▸ zero_value
    refine ⟨⟨r, 0#u8⟩, ?_, ?_, ?_, fun hh => (h hh).elim, fun _ => hz, Or.inl rfl⟩
    · simp only [scalar.Scalar.from_canonical_bytes, ha, bind_ok, hd]
      change (do
        let v ← scalar.Scalar.from_canonical_bytes_loop a 0#u8 0#usize
        subtle.CtOption.new v 0#u8) = _
      rw [hm, bind_tc_ok]
      rfl
    · exact ⟨fun hc => ((by decide : (0#u8 : U8) ≠ 1#u8) hc).elim,
        fun hh => (h hh).elim⟩
    · rw [ValidRust, hz]
      exact Curve448Math.q_pos

private def selectWord (a b : U64) (choice : U8) : U64 :=
  if choice == 1#u8 then b
  else if choice == 0#u8 then a
  else a ^^^ (U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice) &&& (a ^^^ b))

/-- The raw extracted choice byte always gives a successful limbwise selection. -/
theorem rust_scalar_conditional_select_raw_spec (a b : scalar.Scalar) (choice : U8) :
    ∃ r, scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      ∀ k < 7, r.val[k]! =
        (if choice == 1#u8 then b.val[k]!
         else if choice == 0#u8 then a.val[k]!
         else a.val[k]! ^^^ (U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice) &&&
           (a.val[k]! ^^^ b.val[k]!))) := by
  apply spec_exists
  unfold scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select
    scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop
  simp only [Std.bind_pure]
  apply loop.spec_decr_nat (fun (_, _, _, i) => 7 - i.val)
    (fun (a', b', p, i) => a' = a ∧ b' = b ∧ i.val ≤ 7 ∧
      (∀ k < i.val, p.val[k]! = selectWord a.val[k]! b.val[k]! choice))
  · rintro ⟨a', b', p, i⟩ ⟨hea, heb, hi, hp⟩
    subst a'
    subst b'
    by_cases h : i.val < 7
    · obtain ⟨next, hn, hnv⟩ := next_index i (by omega)
      let x := selectWord a.val[i.val]! b.val[i.val]! choice
      have hsel : U64.Insts.SubtleConditionallySelectable.conditional_select
          a.val[i.val]! b.val[i.val]! choice = ok x := by
        unfold U64.Insts.SubtleConditionallySelectable.conditional_select x selectWord
        split
        · rfl
        · split <;> rfl
      simp +zetaHave only [scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        usize_lt, show (7#usize).val = 7 from rfl, h, ite_true, read_eq a i h, read_eq b i h,
        bind_ok, hsel, update_eq p i x h, hn, spec_ok]
      refine ⟨⟨trivial, trivial, by omega, ?_⟩, ?_⟩
      · intro k hk
        change k < next.val at hk
        by_cases he : i.val = k
        · subst k
          exact set_at p i x h
        · rw [set_other p i x he, hp k (by omega)]
      · omega
    · simp only [scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select_loop.body,
        usize_lt, show (7#usize).val = 7 from rfl, h, ite_false, spec_ok]
      exact fun k hk => hp k (by omega)
  · exact ⟨rfl, rfl, by decide, fun k hk => (Nat.not_lt_zero k hk).elim⟩

/-- A Rust `Choice` carries 0 or 1. The raw extracted byte type admits other values. -/
theorem rust_scalar_conditional_select_spec {a b : scalar.Scalar} (ha : ValidRust a)
    (hb : ValidRust b) {choice : subtle.Choice} (hc : choice = 0#u8 ∨ choice = 1#u8) :
    ∃ r, scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok r ∧
      (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) ∧ ValidRust r := by
  obtain ⟨r, hr, hx⟩ := rust_scalar_conditional_select_raw_spec a b choice
  have ha' (h : choice = 0#u8) : r = a := by
    apply array_ext
    intro k hk
    simpa only [h, show (0#u8 == 1#u8) = false from rfl, Bool.false_eq_true, ite_false,
      show (0#u8 == 0#u8) = true from rfl, ite_true] using hx k hk
  have hb' (h : choice = 1#u8) : r = b := by
    apply array_ext
    intro k hk
    simpa only [h, show (1#u8 == 1#u8) = true from rfl, ite_true] using hx k hk
  exact ⟨r, hr, ha', hb', hc.elim (fun h => ha' h ▸ ha) (fun h => hb' h ▸ hb)⟩


/-- Bytes outside the Rust `Choice` domain can produce a noncanonical scalar. -/
theorem rust_scalar_conditional_select_noncanonical :
    ∃ a b : scalar.Scalar, ValidRust a ∧ ValidRust b ∧
      scalar.Scalar.Insts.SubtleConditionallySelectable.conditional_select a b 2#u8 =
        ok scalar.Q ∧ ¬ ValidRust scalar.Q := by
  let a := scalar.Q.set 0#usize 2556006723728458993#u64
  let b := scalar.Q.set 0#usize 2556006723728458994#u64
  obtain ⟨r, hr, hx⟩ := rust_scalar_conditional_select_raw_spec a b 2#u8
  have he : r = scalar.Q := by
    apply array_ext
    intro k hk
    change k < 7 at hk
    have ht : r.val[k]! = selectWord a.val[k]! b.val[k]! 2#u8 := hx k hk
    rw [ht]
    by_cases hz : k = 0
    · subst k
      unfold a b
      rw [scalar.Q]
      decide
    · rw [show a.val[k]! = scalar.Q.val[k]! from set_other _ _ _ (Ne.symm hz),
        show b.val[k]! = scalar.Q.val[k]! from set_other _ _ _ (Ne.symm hz)]
      simp only [selectWord, show (2#u8 == 1#u8) = false from rfl,
        show (2#u8 == 0#u8) = false from rfl, Bool.false_eq_true, ite_false]
      apply UScalar.eq_of_val_eq
      simp only [UScalar.val_xor, UScalar.val_and, Nat.xor_self, Nat.and_zero, Nat.xor_zero]
  refine ⟨a, b, ?_, ?_, he ▸ hr, ?_⟩
  · unfold a ValidRust
    rw [scalar.Q]
    decide
  · unfold b ValidRust
    rw [scalar.Q]
    decide
  · rw [ValidRust, q_value]
    exact Nat.lt_irrefl _

private theorem digits_injective {f g : Nat → Nat} (n : Nat)
    (hf : ∀ k < n, f k < radix) (hg : ∀ k < n, g k < radix)
    (h : digits radix f n = digits radix g n) : ∀ k < n, f k = g k := by
  induction n with
  | zero => exact fun k hk => (Nat.not_lt_zero k hk).elim
  | succ n ih =>
    have hfp : ∀ k < n, f k < radix := fun k hk => hf k (by omega)
    have hgp : ∀ k < n, g k < radix := fun k hk => hg k (by omega)
    have hf' := digits_lt (by decide : 0 < radix) hfp
    have hg' := digits_lt (by decide : 0 < radix) hgp
    rw [digits, digits] at h
    have he := congrArg (· % radix ^ n) h
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hf', Nat.mod_eq_of_lt hg'] at he
    intro k hk
    by_cases hk' : k < n
    · exact ih hfp hgp he k hk'
    · have hk'' : k = n := by omega
      rw [hk'']
      rw [he] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide : 0 < radix)) (Nat.add_left_cancel h)

private theorem scalar_value_injective : Function.Injective toNatRust := by
  intro a b h
  apply array_ext
  intro k hk
  apply UScalar.eq_of_val_eq
  exact digits_injective 7 (fun _ _ => word_lt _) (fun _ _ => word_lt _) h k hk

private def compareLimb (flag : U8) (p : U64 × U64) : Result U8 := do
  let eq ← U64.Insts.SubtleConstantTimeEq.ct_eq p.1 p.2
  ok (flag &&& eq)

private theorem fold_ct_eq (a b : List U64) (h : a.length = b.length) (flag : Bool) :
    (a.zip b).foldlM compareLimb (if flag then 1#u8 else 0#u8) =
      ok (if flag = true ∧ a = b then 1#u8 else 0#u8) := by
  induction a generalizing b flag with
  | nil =>
    cases b with
    | nil => cases flag <;> rfl
    | cons => simp at h
  | cons x xs ih =>
    cases b with
    | nil => simp at h
    | cons y ys =>
      have hlen : xs.length = ys.length := by simpa using h
      rw [List.zip_cons_cons, List.foldlM_cons]
      have hstep : compareLimb (if flag then 1#u8 else 0#u8) (x, y) =
          ok (if flag = true ∧ x = y then 1#u8 else 0#u8) := by
        unfold compareLimb
        simp only [U64.Insts.SubtleConstantTimeEq.ct_eq, bind_ok]
        by_cases hxy : x = y
        · subst y
          simp only [beq_self_eq_true, ite_true, eq_self, and_true]
          cases flag <;> rfl
        · have hbeq : (x == y) = false := by simpa using hxy
          cases flag <;> simp only [hbeq, hxy, Bool.false_eq_true, ite_false, ite_true,
            and_false] <;> rfl
      rw [hstep, bind_tc_ok]
      by_cases hxy : x = y
      · subst y
        simpa only [List.cons.injEq, true_and, and_true] using ih ys hlen flag
      · simpa only [hxy, List.cons.injEq, false_and, and_false, Bool.false_eq_true,
          ite_false] using ih ys hlen false

/-- Limb comparison computes equality of the represented integers. -/
theorem rust_scalar_ct_eq_spec (a b : scalar.Scalar) :
    scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if toNatRust a = toNatRust b then 1#u8 else 0#u8) := by
  have hlen : a.val.length = b.val.length := by simp
  have hv : (a.val = b.val) ↔ toNatRust a = toNatRust b :=
    ⟨fun h => congrArg toNatRust (Std.Array.ext a b h),
      fun h => congrArg Std.Array.val (scalar_value_injective h)⟩
  simp only [scalar.Scalar.Insts.SubtleConstantTimeEq.ct_eq, lift, bind_ok,
    Slice.Insts.SubtleConstantTimeEq.ct_eq, Std.Array.val_to_slice, hlen, bne_self_eq_false,
    Bool.false_eq_true, ite_false]
  change (a.val.zip b.val).foldlM compareLimb 1#u8 = _
  simpa only [true_and, hv, ite_true] using fold_ct_eq a.val b.val hlen true

theorem rust_scalar_is_zero_spec (a : scalar.Scalar) :
    scalar.Scalar.is_zero a = ok (if toNatRust a = 0 then 1#u8 else 0#u8) := by
  simp only [scalar.Scalar.is_zero, zero_result, bind_ok, rust_scalar_ct_eq_spec, zero_value]

private theorem div_rem_index (i : Usize) :
    ∃ j k : Usize, i / 64#usize = ok j ∧ i % 64#usize = ok k ∧
      j.val = i.val / 64 ∧ k.val = i.val % 64 := by
  obtain ⟨j, hj, hjv⟩ := spec_exists (Usize.div_spec i (y := 64#usize) (by decide))
  obtain ⟨k, hk, hkv⟩ := spec_exists (Usize.rem_spec i (y := 64#usize) (by decide))
  exact ⟨j, k, hj, hk, hjv, hkv⟩

private theorem shift_mask (x : U64) (k : Usize) (hk : k.val < 64) :
    ∃ z : U64, x >>> k = ok z ∧ (z &&& 1#u64).val = (x.val / 2 ^ k.val) % 2 := by
  obtain ⟨z, hz, hv, _⟩ := spec_exists (U64.ShiftRight_spec x k hk)
  refine ⟨z, hz, ?_⟩
  rw [UScalar.val_and, hv, Nat.shiftRight_eq_div_pow]
  exact Nat.and_one_is_mod _

private theorem digit_bit (a : scalar.Scalar) (j k : Nat) (hj : j < 7) (hk : k < 64) :
    (toNatRust a / 2 ^ (64 * j + k)) % 2 = (word a j / 2 ^ k) % 2 := by
  have hlo : digits radix (word a) j < radix ^ j :=
    digits_lt (by decide) (fun _ _ => word_lt _)
  have hs := digits_split radix (word a) j (7 - j)
  rw [show j + (7 - j) = 7 by omega] at hs
  have hdiv : toNatRust a / radix ^ j = digits radix (fun n => word a (j + n)) (7 - j) := by
    change digits radix (word a) 7 / radix ^ j = _
    rw [hs, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hlo, zero_add]
  have hup := digits_split radix (fun n => word a (j + n)) 1 (7 - j - 1)
  rw [show 1 + (7 - j - 1) = 7 - j by omega] at hup
  have hd : digits radix (fun n => word a (j + n)) 1 = word a j := by
    simp only [digits, pow_zero, one_mul, zero_add, add_zero]
  have hr : radix = 2 ^ k * (2 * 2 ^ (64 - (k + 1))) := by
    have he : k + (64 - (k + 1) + 1) = 64 := by omega
    rw [← pow_succ' 2 (64 - (k + 1)), ← pow_add, he]
    rfl
  rw [pow_add, pow_mul, ← Nat.div_div_eq_div_mul]
  change (toNatRust a / radix ^ j / 2 ^ k) % 2 = _
  rw [hdiv, hup, hd, pow_one, hr, mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    mul_assoc, Nat.add_mul_mod_self_left]

/-- The MIR accepts every `usize`. Indices past the seven stored limbs read zero. -/
theorem rust_scalar_bit_spec (a : scalar.Scalar) (i : Usize) :
    scalar.Scalar.bit a i =
      ok (if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u8 else 0#u8) := by
  obtain ⟨j, k, hj, hk, hjv, hkv⟩ := div_rem_index i
  have hk64 : k.val < 64 := hkv ▸ Nat.mod_lt _ (by decide)
  let x := if j.val < 7 then a.val[j.val]! else 0#u64
  have hget : a.val[j.val]? = if j.val < 7 then some a.val[j.val]! else none := by
    have hlen : a.val.length = 7 := Std.Array.property a
    by_cases h : j.val < 7
    · have hh : j.val < a.val.length := by rw [hlen]; exact h
      rw [ite_eq_left h, List.getElem?_eq_getElem hh, getElem!_pos a.val j.val hh]
    · simp only [ite_eq_right h]
      exact List.getElem?_eq_none (by omega)
  have hbit : (x.val / 2 ^ k.val) % 2 = (toNatRust a / 2 ^ i.val) % 2 := by
    by_cases h : j.val < 7
    · have he : 64 * j.val + k.val = i.val := by rw [hjv, hkv, Nat.div_add_mod]
      rw [← he, digit_bit a j.val k.val h hk64, show x = a.val[j.val]! from ite_eq_left h]
    · have hi : 448 ≤ i.val := by omega
      have ha : toNatRust a < 2 ^ 448 :=
        digits_lt (b := radix) (f := word a) (n := 7) (by decide) (fun _ _ => word_lt _)
      rw [Nat.div_eq_of_lt (ha.trans_le (Nat.pow_le_pow_right (by decide) hi)),
        show x = 0#u64 from ite_eq_right h]
      simp
  obtain ⟨z, hz, hv⟩ := shift_mask x k hk64
  let masked := z &&& 1#u64
  have hm : masked.val = (toNatRust a / 2 ^ i.val) % 2 := hv.trans hbit
  have hmval : masked = if (toNatRust a / 2 ^ i.val) % 2 = 1 then 1#u64 else 0#u64 := by
    apply UScalar.eq_of_val_eq
    rw [hm]
    split <;> simp_all
  have hx : core.option.Option.unwrap_or a.val[j.val]? 0#u64 = x := by
    unfold x
    rw [hget]
    split <;> rfl
  simp only [scalar.Scalar.bit, lift, hj, hk, core.slice.Slice.get,
    core.slice.index.Usize.get, Slice.getElem?_Usize_eq, Std.Array.val_to_slice, bind_ok,
    subtle.Choice.Insts.CoreConvertFromU8.from]
  have hu : core.option.OptionShared0T.copied core.marker.CopyU64 a.val[j.val]? =
      ok a.val[j.val]? := by cases a.val[j.val]? <;> rfl
  simp only [hu, bind_ok]
  rw [hx, hz, bind_ok]
  change ok (UScalar.cast .U8 masked) = _
  rw [hmval]
  split <;> rfl


/-- Canonical values have no set bits at or above bit 446. -/
theorem rust_scalar_bit_high_spec {a : scalar.Scalar} (ha : ValidRust a) (i : Usize)
    (hi : 446 ≤ i.val) : scalar.Scalar.bit a i = ok 0#u8 := by
  have hb : toNatRust a < 2 ^ i.val :=
    (Nat.lt_trans ha (by decide : Curve448Math.q < 2 ^ 446)).trans_le
      (Nat.pow_le_pow_right (by decide) hi)
  rw [rust_scalar_bit_spec, Nat.div_eq_of_lt hb]
  rfl

private theorem q_minus_two_result :
    ∃ e : scalar.Scalar, scalar.Q_MINUS_TWO = ok e ∧ toNatRust e = order - 2 := by
  let e := scalar.Q.set 0#usize 2556006723728458993#u64
  refine ⟨e, ?_, ?_⟩
  · rw [scalar.Q_MINUS_TWO]
    simp only [read_eq scalar.Q 0#usize (by decide), bind_ok]
    have hsub : scalar.Q.val[(0#usize).val]! - 2#u64 = ok 2556006723728458993#u64 := by
      rw [scalar.Q]
      rfl
    rw [hsub, bind_ok, update_eq scalar.Q 0#usize _ (by decide)]
  · unfold e
    rw [scalar.Q]
    decide

private theorem invert_power (a : scalar.Scalar) (ha : ValidRust a) :
    scalar.Scalar.invert a ⦃ r =>
      ValidRust r ∧ toNatRust r = toNatRust a ^ (order - 2) % order ⦄ := by
  obtain ⟨e, he, hev⟩ := q_minus_two_result
  simp only [scalar.Scalar.invert, one_result, bind_ok, scalar.Scalar.invert_loop]
  -- The accumulator represents the exponent prefix above the next bit.
  apply loop.spec_decr_nat (fun (_, i) => i.val)
    (fun (r, i) => i.val ≤ 446 ∧ ValidRust r ∧
      toNatRust r = toNatRust a ^ (toNatRust e / 2 ^ i.val) % order)
  · rintro ⟨r, i⟩ ⟨hi, hr, hrv⟩
    by_cases hz : i = 0#usize
    · subst i
      simpa only [scalar.Scalar.invert_loop.body, bne_self_eq_false, Bool.false_eq_true,
        ite_false, spec_ok, show (0#usize).val = 0 from rfl, pow_zero, Nat.div_one, hev] using
        And.intro hr hrv
    · have hib : 0 < i.val := by
        by_contra! h
        exact hz (UScalar.eq_of_val_eq (show i.val = 0 by omega))
      obtain ⟨j, hj, hjv, _⟩ := spec_exists (Usize.sub_spec (x := i) (y := 1#usize) hib)
      have hj' : j.val + 1 = i.val := by change j.val = i.val - 1 at hjv; omega
      obtain ⟨sq, hsq, hsv, hsval⟩ := rust_scalar_mul_trait_spec hr hr
      obtain ⟨w, k, hw, hk, hwv, hkv⟩ := div_rem_index j
      have hw7 : w.val < 7 := by omega
      have hk64 : k.val < 64 := by omega
      obtain ⟨shifted, hshift, hmask⟩ := shift_mask e.val[w.val]! k hk64
      have hidx : 64 * w.val + k.val = j.val := by rw [hwv, hkv, Nat.div_add_mod]
      have hbit : (shifted &&& 1#u64).val = (toNatRust e / 2 ^ j.val) % 2 := by
        rw [hmask, ← digit_bit e w.val k.val hw7 hk64, hidx]
      let processed := toNatRust e / 2 ^ i.val
      let bit := (toNatRust e / 2 ^ j.val) % 2
      have hprefix : toNatRust e / 2 ^ j.val = 2 * processed + bit := by
        dsimp only [processed, bit]
        rw [← hj', pow_succ, ← Nat.div_div_eq_div_mul, Nat.div_add_mod]
      have hsquare : toNatRust sq = toNatRust a ^ (2 * processed) % order := by
        calc
          _ = (toNatRust a ^ processed * toNatRust a ^ processed) % order := by
            rw [hsval, hrv, ← Nat.mul_mod]
          _ = _ := by rw [← pow_add, two_mul]
      have hcond : (i != 0#usize) = true := by simpa using hz
      simp +zetaHave only [scalar.Scalar.invert_loop.body, hcond, ite_true, hj, hsq, he,
        hw, read_eq e w hw7, hk, hshift, bind_ok, lift]
      by_cases h : (shifted &&& 1#u64) = 1#u64
      · obtain ⟨res, hres, hvalid, hv⟩ := rust_scalar_mul_trait_spec hsv ha
        simp only [ite_eq_left h, hres, bind_ok, spec_ok]
        refine ⟨⟨by omega, hvalid, ?_⟩, ?_⟩
        · have h1 : bit = 1 := hbit.symm.trans (congrArg UScalar.val h)
          change toNatRust res = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
          rw [hprefix, h1, pow_succ, hv, hsquare, Nat.mod_mul_mod]
        · omega
      · simp only [ite_eq_right h, spec_ok]
        refine ⟨⟨by omega, hsv, ?_⟩, ?_⟩
        · have hn : bit ≠ 1 := fun hb => h (UScalar.eq_of_val_eq (hbit.trans hb))
          have h0 : bit = 0 := by dsimp only [bit] at hn ⊢; omega
          change toNatRust sq = toNatRust a ^ (toNatRust e / 2 ^ j.val) % order
          rw [hprefix, h0, add_zero, hsquare]
        · omega
  · refine ⟨by decide, by unfold ValidRust; decide, ?_⟩
    have hb : toNatRust e < 2 ^ 446 := by rw [hev]; decide
    change 1 = toNatRust a ^ (toNatRust e / 2 ^ 446) % order
    rw [Nat.div_eq_of_lt hb, pow_zero, Nat.mod_eq_of_lt (by decide : 1 < order)]

private theorem order_prime : Nat.Prime order := by
  refine Nat.prime_def_lt.mpr ⟨by decide, fun m hm hd => ?_⟩
  by_cases h : 1 < m
  · exact (Curve448Math.PrimeQ.q_prime m h hm hd).elim
  · have h0 : m ≠ 0 := by
      intro hm0
      exact (Nat.ne_of_gt Curve448Math.q_pos) (Nat.zero_dvd.mp (hm0 ▸ hd))
    omega

-- The units are exactly the nonzero residues for a prime modulus. Lagrange's
-- theorem in the group of units gives Fermat's little theorem.
private theorem fermat_zmod {p : Nat} (hp : Nat.Prime p) {a : ZMod p} (ha : a ≠ 0) :
    a ^ (p - 1) = 1 := by
  let : NeZero p := NeZero.of_pos hp.pos
  let : Fact (1 < p) := ⟨hp.one_lt⟩
  have hunit (b : ZMod p) (hb : b ≠ 0) : IsUnit b := by
    have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hb ((ZMod.val_eq_zero b).mp h))
    have hcop : b.val.Coprime p :=
      (hp.coprime_iff_not_dvd.mpr (fun hd => (Nat.not_le_of_lt (ZMod.val_lt b))
        (Nat.le_of_dvd hpos hd))).symm
    exact ⟨ZMod.unitOfCoprime b.val hcop,
      (ZMod.coe_unitOfCoprime b.val hcop).trans (ZMod.natCast_zmod_val b)⟩
  let e : (ZMod p)ˣ ≃ {b : ZMod p // b ≠ 0} :=
    Equiv.ofBijective (fun u => ⟨u.val, u.ne_zero⟩)
      ⟨fun _ _ he => Units.ext (congrArg Subtype.val he), fun b => by
        obtain ⟨u, hu⟩ := hunit b.val b.property
        exact ⟨u, Subtype.ext hu⟩⟩
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [Fintype.card_congr e, Fintype.card_subtype_compl (· = (0 : ZMod p)),
      Fintype.card_subtype_eq, ZMod.card]
  obtain ⟨u, hu⟩ := hunit a ha
  have hpow : u ^ (p - 1) = 1 := by
    rw [← hcard]
    exact pow_card_eq_one
  rw [← hu, ← Units.val_pow_eq_pow_val, hpow]
  rfl

private theorem fermat_inverse {x : Nat} (hx : x < order) (hnz : x ≠ 0) :
    (x * (x ^ (order - 2) % order)) % order = 1 := by
  have hxn : (x : ZMod order) ≠ 0 := by
    intro h
    apply hnz
    rw [← ZMod.val_natCast_of_lt hx, h, ZMod.val_zero]
  have hp := fermat_zmod order_prime hxn
  have hxpow : ((x * x ^ (order - 2) : Nat) : ZMod order) = 1 := by
    rw [Nat.cast_mul, Nat.cast_pow, ← pow_succ', show order - 2 + 1 = order - 1 by decide]
    exact hp
  rw [Nat.mul_mod_mod]
  have he := congrArg ZMod.val hxpow
  simpa only [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by decide : 1 < order)] using he

theorem rust_scalar_invert_spec {a : scalar.Scalar} (ha : ValidRust a) :
    ∃ r, scalar.Scalar.invert a = ok r ∧ ValidRust r ∧
      toNatRust r = toNatRust a ^ (Curve448Math.q - 2) % Curve448Math.q ∧
      (toNatRust a ≠ 0 → (toNatRust a * toNatRust r) % Curve448Math.q = 1) ∧
      (toNatRust a = 0 → toNatRust r = 0) := by
  obtain ⟨r, hr, hv, hpow⟩ := spec_exists (invert_power a ha)
  refine ⟨r, hr, hv, hpow, ?_, ?_⟩
  · intro hnz
    rw [hpow]
    exact fermat_inverse ha hnz
  · intro hz
    have hzero {n p : Nat} (hn : n ≠ 0) : (0 : Nat) ^ n % p = 0 := by
      rw [zero_pow hn, Nat.zero_mod]
    exact hpow.trans ((congrArg (fun n : Nat => n ^ (order - 2) % order) hz).trans
      (hzero (by decide : order - 2 ≠ 0)))

end Curve448Core.ScalarCompleteProofs
