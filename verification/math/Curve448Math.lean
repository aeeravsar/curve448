import Init.Data.Vector

namespace Curve448Math

/-- The Goldilocks prime `p = 2^448 - 2^224 - 1`. -/
def p : Nat := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffeffffffffffffffffffffffffffffffffffffffffffffffffffffffff

/-- The prime subgroup order `q` of Curve448 / Ed448 / Decaf448. -/
def q : Nat := 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffff7cca23e9c44edb49aed63690216cc2728dc58f552378c292ab5844f3

/-- Edwards448 curve parameter `d = -39081 mod p`. -/
def dNeg : Nat := 39081

theorem p_pos : 0 < p := by decide
theorem q_pos : 0 < q := by decide

set_option exponentiation.threshold 512 in
theorem p_eq_goldilocks : p = 2 ^ 448 - 2 ^ 224 - 1 := by
  decide

set_option exponentiation.threshold 512 in
theorem q_eq_rfc :
    q = 2 ^ 446 - 13818066809895115352007386748515426880336692474882178609894547503885 := by
  decide


def c : Nat := 2 ^ 446 - q
def fourC : Nat := 4 * c

set_option exponentiation.threshold 512 in
theorem q_add_c : q + c = 2 ^ 446 := by decide
set_option exponentiation.threshold 512 in
theorem four_q_add_fourC : 4 * q + fourC = 2 ^ 448 := by decide

/-- Interpret bytes in little-endian order. -/
def leBytesList : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leBytesList bs

def leBytes (b : Vector UInt8 n) : Nat := leBytesList b.toList

private def writeBytes : Nat → Nat → List UInt8
  | 0, _ => []
  | n + 1, x => UInt8.ofNat x :: writeBytes n (x / 256)

private theorem writeBytes_length (n x : Nat) : (writeBytes n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [writeBytes, ih]

def toLEBytes (n x : Nat) : Vector UInt8 n :=
  ⟨(writeBytes n x).toArray, by simp [writeBytes_length]⟩

theorem leBytes_toLEBytes {n x : Nat} (hx : x < 256 ^ n) :
    leBytes (toLEBytes n x) = x := by
  simp only [leBytes, toLEBytes, Vector.toList_mk]
  induction n generalizing x with
  | zero => exact (Nat.lt_one_iff.mp hx).symm
  | succ n ih =>
    have hdiv : x / 256 < 256 ^ n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa only [Nat.pow_succ] using hx)
    simp only [writeBytes, leBytesList, UInt8.toNat_ofNat', ih hdiv, Nat.mod_add_div]

theorem toLEBytes_leBytes (b : Vector UInt8 n) : toLEBytes n (leBytes b) = b := by
  have h (bs : List UInt8) : writeBytes bs.length (leBytesList bs) = bs := by
    induction bs with
    | nil => rfl
    | cons x xs ih =>
      have hd : x.toNat < 256 := x.toNat_lt_size
      simp only [List.length_cons, writeBytes, leBytesList,
        Nat.add_mul_div_left _ _ (by decide : 0 < 256), Nat.div_eq_of_lt hd,
        Nat.zero_add, ih]
      congr 1
      apply UInt8.toNat_inj.mp
      simp
  apply Vector.toList_inj.mp
  simp only [toLEBytes, leBytes, Vector.toList_mk]
  simpa only [Vector.length_toList] using h b.toList

theorem leBytes_push (b : Vector UInt8 n) (x : UInt8) :
    leBytes (b.push x) = leBytes b + 256 ^ n * x.toNat := by
  have h (bs : List UInt8) :
      leBytesList (bs ++ [x]) = leBytesList bs + 256 ^ bs.length * x.toNat := by
    induction bs with
    | nil => simp [leBytesList]
    | cons a bs ih =>
      simp only [List.cons_append, leBytesList, List.length_cons, ih, Nat.pow_succ]
      rw [Nat.mul_add, Nat.add_assoc, Nat.mul_left_comm 256, Nat.mul_assoc]
  simpa only [leBytes, Vector.toList_push, Vector.length_toList] using h b.toList

end Curve448Math
