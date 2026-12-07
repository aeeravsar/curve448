import Init.Data.Vector

/-!
# FIPS 202 SHAKE256

The state has 25 little-endian 64-bit lanes in order `x + 5*y`. The sponge
uses a 136-byte rate and a 64-byte capacity. Inputs and outputs are byte aligned.
-/

namespace Curve448Math.Shake256

abbrev State := Vector UInt64 25

def rate : Nat := 136

def rotate (lane : UInt64) (n : Nat) : UInt64 :=
  UInt64.ofBitVec (lane.toBitVec.rotateLeft n)

def lane (s : State) (x y : Fin 5) : UInt64 :=
  s[x.val + 5 * y.val]'(by omega)

def columnParity (s : State) (x : Fin 5) : UInt64 :=
  lane s x 0 ^^^ lane s x 1 ^^^ lane s x 2 ^^^ lane s x 3 ^^^ lane s x 4

def theta (s : State) : State :=
  Vector.ofFn fun i =>
    let x : Fin 5 := ⟨i.val % 5, by omega⟩
    let d := columnParity s (x + 4) ^^^ rotate (columnParity s (x + 1)) 1
    s[i] ^^^ d

/-- FIPS 202 Table 2, indexed by source lane. -/
def rhoOffsets : Vector Nat 25 := #v[
  0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]

def rho (s : State) : State :=
  Vector.ofFn fun i => rotate s[i] rhoOffsets[i]

/-- The source of destination (x,y) is (x + 3*y mod 5, x). -/
def pi (s : State) : State :=
  Vector.ofFn fun i =>
    let x : Fin 5 := ⟨i.val % 5, by omega⟩
    let y : Fin 5 := ⟨i.val / 5, by omega⟩
    lane s (x + 3 * y) x

def chi (s : State) : State :=
  Vector.ofFn fun i =>
    let x : Fin 5 := ⟨i.val % 5, by omega⟩
    let y : Fin 5 := ⟨i.val / 5, by omega⟩
    s[i] ^^^ (~~~(lane s (x + 1) y) &&& lane s (x + 2) y)

def keccakRC : Vector UInt64 24 := #v[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

/-- One clock of the Algorithm 5 LFSR. Bit zero is R[0]. -/
def lfsrStep (r : UInt8) : UInt8 :=
  (r <<< 1) ^^^ (if r &&& 0x80 = 0 then 0 else 0x71)

private def lfsr (r : UInt8) : Nat → UInt8
  | 0 => r
  | n + 1 =>
    match lfsrStep r with
    | ⟨⟨⟨0, h⟩⟩⟩ => lfsr ⟨⟨⟨0, h⟩⟩⟩ n
    | ⟨⟨⟨m + 1, h⟩⟩⟩ => lfsr ⟨⟨⟨m + 1, h⟩⟩⟩ n

def rc (t : Nat) : Bool :=
  lfsr 1 (t % 255) &&& 1 != 0

def generatedRC (round : Nat) : UInt64 :=
  (List.range 7).foldl (fun w j =>
    if rc (j + 7 * round) then w ||| (1 <<< UInt64.ofNat (2^j - 1)) else w) 0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem keccakRC_matches_lfsr :
    keccakRC = Vector.ofFn (fun i => generatedRC i.val) := by decide +kernel

def iota (s : State) (round : Nat) : State :=
  s.set 0 (s[0] ^^^ keccakRC.toArray[round]!)

/-- Force each lane to a numeral before the next round during kernel reduction. -/
private def forceWord (w : UInt64) (k : UInt64 → α) : α :=
  match w with
  | ⟨⟨⟨0, h⟩⟩⟩ => k ⟨⟨⟨0, h⟩⟩⟩
  | ⟨⟨⟨n + 1, h⟩⟩⟩ => k ⟨⟨⟨n + 1, h⟩⟩⟩

private theorem forceWord_eq (w : UInt64) (k : UInt64 → α) : forceWord w k = k w := by
  obtain ⟨⟨⟨n, h⟩⟩⟩ := w
  cases n <;> rfl

private def forceWords (s : List UInt64) (k : (xs : List UInt64) → xs.length = s.length → α) : α :=
  match s with
  | [] => k [] rfl
  | w :: ws => forceWord w fun x => forceWords ws fun xs h => k (x :: xs) (congrArg (· + 1) h)

private theorem forceWords_eq (s : List UInt64) (k : (xs : List UInt64) → xs.length = s.length → α) :
    forceWords s k = k s rfl := by
  induction s with
  | nil => rfl
  | cons w ws ih => simp only [forceWords, forceWord_eq, ih]

private def forceState (s : State) (k : State → α) : α :=
  forceWords s.toList fun xs h => k ⟨xs.toArray, by simpa using h⟩

private theorem forceState_eq (s : State) (k : State → α) : forceState s k = k s := by
  rw [forceState, forceWords_eq]
  rfl

def keccakRound (s : State) (round : Nat) : State :=
  forceState (theta s) fun t =>
  forceState (rho t) fun r =>
  forceState (pi r) fun p =>
  forceState (chi p) fun c =>
  iota c round

theorem keccakRound_eq (s : State) (round : Nat) :
    keccakRound s round = iota (chi (pi (rho (theta s)))) round := by
  simp only [keccakRound, forceState_eq]

/-- Apply `count` consecutive rounds beginning at `round`. -/
def rounds (s : State) (round : Nat) : Nat → State
  | 0 => s
  | count + 1 => forceState (keccakRound s round) fun next => rounds next (round + 1) count

theorem rounds_succ (s : State) (round count : Nat) :
    rounds s round (count + 1) = rounds (keccakRound s round) (round + 1) count :=
  forceState_eq _ _

def keccakF1600 (s : State) : State := rounds s 0 24

def zeroState : State := Vector.replicate 25 0

/-- XOR one little-endian byte into the rate portion of the state. -/
def xorByte (s : State) (i : Nat) (b : UInt8) : State :=
  if b = 0 then s
  else if h : i / 8 < 25 then
    s.set (i / 8) (s[i / 8] ^^^ (UInt64.ofBitVec (b.toBitVec.setWidth 64 <<< (8 * (i % 8))))) h
  else s

/-- XOR consecutive bytes starting at byte offset `i`. -/
def xorBytes (s : State) (i : Nat) : List UInt8 → State
  | [] => s
  | b :: bs => xorBytes (xorByte s i b) (i + 1) bs

def absorbBlock (s : State) (bytes : List UInt8) : State :=
  keccakF1600 (xorBytes s 0 bytes)

structure AbsorbState where
  state : State
  pending : List UInt8

def absorbByte (a : AbsorbState) (b : UInt8) : AbsorbState :=
  let pending := a.pending ++ [b]
  if pending.length = rate then ⟨absorbBlock a.state pending, []⟩
  else ⟨a.state, pending⟩

/-- Absorb full rate blocks and retain the final partial block. -/
def absorb (msg : List UInt8) : AbsorbState :=
  msg.foldl absorbByte ⟨zeroState, []⟩

/-- The four SHAKE domain bits and the first padding bit occupy `0x1f`.
The last padding bit shares that byte if it is at the end of the block. -/
def pad (pending : List UInt8) : List UInt8 :=
  if pending.length = rate - 1 then pending ++ [0x9f]
  else pending ++ [0x1f] ++ List.replicate (rate - pending.length - 2) 0 ++ [0x80]

def readByte (s : State) (i : Nat) : UInt8 :=
  UInt8.ofBitVec ((s.toArray[i / 8]!.toBitVec >>> (8 * (i % 8))).setWidth 8)

/-- Read bytes from the current rate block, permuting at each boundary. -/
def squeezeFrom (s : State) (i : Nat) : Nat → List UInt8
  | 0 => []
  | n + 1 =>
    readByte s i :: if i + 1 = rate then forceState (keccakF1600 s) (fun next => squeezeFrom next 0 n)
                    else squeezeFrom s (i + 1) n

def squeeze (s : State) (length : Nat) : List UInt8 :=
  forceState s (fun next => squeezeFrom next 0 length)

theorem squeeze_eq (s : State) (length : Nat) : squeeze s length = squeezeFrom s 0 length :=
  forceState_eq _ _

theorem squeezeFrom_succ (s : State) (i n : Nat) :
    squeezeFrom s i (n + 1) =
      readByte s i :: if i + 1 = rate then squeezeFrom (keccakF1600 s) 0 n
                      else squeezeFrom s (i + 1) n := by
  simp only [squeezeFrom, forceState_eq]

def shake256 (msg : List UInt8) (outLen : Nat) : List UInt8 :=
  let a := absorb msg
  squeeze (absorbBlock a.state (pad a.pending)) outLen

private def hexBytes (s : String) : List UInt8 :=
  let nibble (c : Char) := if c ≤ '9' then c.toNat - '0'.toNat else c.toNat - 'a'.toNat + 10
  let rec pairs : List Char → List UInt8
    | hi :: lo :: cs => UInt8.ofNat (16 * nibble hi + nibble lo) :: pairs cs
    | _ => []
  pairs s.toList

-- NIST SHAKE256_Msg0, the first 256 and 512 bits of the published output.
-- https://csrc.nist.gov/csrc/media/projects/cryptographic-standards-and-guidelines/documents/examples/shake256_msg0.pdf

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem shake256_empty_32 :
    shake256 [] 32 = hexBytes "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f" := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem shake256_empty_64 :
    shake256 [] 64 = hexBytes
      "46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762fd75dc4ddd8c0f200cb05019d67b592f6fc821c49479ab48640292eacb3b7c4be" := by
  decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem shake256_abc_32 :
    shake256 [97, 98, 99] 32 = hexBytes "483366601360a8771c6863080cc4114d8db44530f8f1e1ee4f94ea37e78b5739" := by
  decide +kernel

end Curve448Math.Shake256
