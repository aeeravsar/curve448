import Curve448Math
import Std

/-!
# Primality of the Curve448 subgroup order

The ECPP bound used here is the elementary bound of two affine points per
abscissa, plus the point at infinity. The group law uses the chord-and-tangent
formulas and the associativity argument of Sander Zwegers (arXiv:2401.02346).
-/

namespace Curve448Math.PrimeQ

open Lean.Grind

private def Prime (n : Nat) : Prop :=
  1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

private theorem primeFactor {n : Nat} (hn : 1 < n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    · have : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by
        apply Classical.byContradiction
        intro noFactor
        exact h ⟨hn, fun k hk hkn hd => noFactor ⟨k, hk, hkn, hd⟩⟩
      obtain ⟨k, hk, hkn, hd⟩ := this
      obtain ⟨p, hp, hpk⟩ := ih k hkn hk
      exact ⟨p, hp, Nat.dvd_trans hpk hd⟩

private theorem prime_of_large_factors {n : Nat} (hn : 1 < n)
    (large : ∀ p, Prime p → p ∣ n → n < p * p) : Prime n := by
  refine ⟨hn, fun k hk hkn hd => ?_⟩
  obtain ⟨m, hm⟩ := hd
  have hm' : 1 < m := by
    apply Classical.byContradiction
    intro h
    have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> simp_all
  obtain ⟨p, hp, hpk⟩ := primeFactor hk
  obtain ⟨t, ht, htm⟩ := primeFactor hm'
  have dp : p ∣ n := Nat.dvd_trans hpk ⟨m, hm⟩
  have dt : t ∣ n := Nat.dvd_trans htm ⟨k, hm.trans (Nat.mul_comm ..)⟩
  have hp' := Nat.le_of_dvd (by omega : 0 < k) hpk
  have ht' := Nat.le_of_dvd (by omega : 0 < m) htm
  rcases Nat.le_total p t with h | h
  · exact (Nat.not_lt_of_ge (by rw [hm]; exact Nat.mul_le_mul hp' (Nat.le_trans h ht'))) (large p hp dp)
  · exact (Nat.not_lt_of_ge (by rw [hm]; exact Nat.mul_le_mul (Nat.le_trans h hp') ht')) (large t ht dt)

section Curve

variable {F : Type} [Field F]

private theorem mul_cancel₀ {c x y : F} (hc : c ≠ 0) (h : c * x = c * y) : x = y := by
  have h₀ : c * (x - y) = 0 := by grobner
  rcases Field.of_mul_eq_zero h₀ with h₀ | h₀
  · exact False.elim (hc h₀)
  · grobner

private theorem mul_ne₀ {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 :=
  fun h => (Field.of_mul_eq_zero h).elim hx hy

private theorem sub_ne₀ {x y : F} (h : x ≠ y) : x - y ≠ 0 :=
  fun hz => h (by grobner)

private theorem square_eq {x y : F} (h : x ^ 2 = y ^ 2) : x = y ∨ x = -y := by
  have hz : (x - y) * (x + y) = 0 := by grobner
  rcases Field.of_mul_eq_zero hz with hz | hz
  · exact Or.inl (by grobner)
  · exact Or.inr (by grobner)

private structure Affine (a b : F) where
  x : F
  y : F
  onCurve : y ^ 2 = x ^ 3 + a * x + b

private theorem Affine.ext {a b : F} {P Q : Affine a b}
    (hx : P.x = Q.x) (hy : P.y = Q.y) : P = Q := by
  cases P; cases Q; cases hx; cases hy; rfl

private def Affine.flip {a b : F} (P : Affine a b) : Affine a b :=
  ⟨P.x, -P.y, by have h := P.onCurve; grobner⟩

@[local simp] private theorem Affine.flip_x {a b : F} (P : Affine a b) : P.flip.x = P.x :=
  rfl

@[local simp] private theorem Affine.flip_y {a b : F} (P : Affine a b) : P.flip.y = -P.y :=
  rfl

@[local simp] private theorem Affine.flip_flip {a b : F} (P : Affine a b) :
    P.flip.flip = P := by
  apply Affine.ext <;> simp [AddCommGroup.neg_neg]

private theorem Affine.eq_or_flip {a b : F} {P Q : Affine a b} (h : P.x = Q.x) :
    P = Q ∨ P = Q.flip := by
  have hs : P.y ^ 2 = Q.y ^ 2 := by rw [P.onCurve, Q.onCurve, h]
  exact (square_eq hs).imp (Affine.ext h) (Affine.ext h)

/-- A nonvertical chord, with its tangent condition included when the points
coincide. The second equation is the divided difference of the curve equation. -/
private structure Chord {a b : F} (P Q : Affine a b) (m : F) : Prop where
  line : Q.y - P.y = m * (Q.x - P.x)
  coeff : P.x ^ 2 + P.x * Q.x + Q.x ^ 2 + a = m * (P.y + Q.y)

private theorem Chord.symm {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    Chord Q P m := ⟨by have := h.line; grobner, by have := h.coeff; grobner⟩

private theorem Chord.flip {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    Chord P.flip Q.flip (-m) := by
  have hl := h.line
  have hc := h.coeff
  constructor <;> simp only [Affine.flip_x, Affine.flip_y] <;> grobner

private theorem Chord.secant {a b : F} {P Q : Affine a b} {m : F}
    (hx : P.x ≠ Q.x) (hl : Q.y - P.y = m * (Q.x - P.x)) : Chord P Q m := by
  refine ⟨hl, mul_cancel₀ (sub_ne₀ (Ne.symm hx)) ?_⟩
  have hp := P.onCurve
  have hq := Q.onCurve
  calc
    _ = Q.y ^ 2 - P.y ^ 2 := by grobner
    _ = _ := by grobner

private theorem Chord.tangent {a b : F} {P : Affine a b} {m : F}
    (h : 3 * P.x ^ 2 + a = m * (2 * P.y)) : Chord P P m :=
  ⟨by grobner, by grobner⟩

open Classical in
private noncomputable def Affine.slope {a b : F} (P Q : Affine a b) : F :=
  if P.x = Q.x then (3 * P.x ^ 2 + a) / (2 * P.y)
  else (Q.y - P.y) / (Q.x - P.x)

private theorem Affine.chord {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} (hn : Q ≠ P.flip) : Chord P Q (P.slope Q) := by
  unfold Affine.slope
  split
  · rename_i hx
    rcases Affine.eq_or_flip hx.symm with h | h
    · subst Q
      apply Chord.tangent
      have hy : P.y ≠ 0 := fun hy => hn (Affine.ext rfl (by simp [hy, AddCommGroup.neg_zero]))
      exact (Field.div_mul_cancel (mul_ne₀ h₂ hy)).symm
    · exact False.elim (hn h)
  · rename_i hx
    apply Chord.secant hx
    exact (Field.div_mul_cancel (sub_ne₀ (Ne.symm hx))).symm

private theorem Chord.slope_eq {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} {m : F} (hn : Q ≠ P.flip) (h : Chord P Q m) : m = P.slope Q := by
  have hs := Affine.chord h₂ hn
  by_cases hx : P.x = Q.x
  · rcases Affine.eq_or_flip hx.symm with h' | h'
    · subst Q
      have hy : P.y + P.y ≠ 0 := by
        have he : P.y + P.y = 2 * P.y := by grobner
        rw [he]
        exact mul_ne₀ h₂ (fun hy => hn (Affine.ext rfl (by simp [hy, AddCommGroup.neg_zero])))
      apply mul_cancel₀ hy
      have h₁ := h.coeff
      have h₂ := hs.coeff
      grobner
    · exact False.elim (hn h')
  · apply mul_cancel₀ (sub_ne₀ (Ne.symm hx))
    have h₁ := h.line
    have h₂ := hs.line
    grobner

private def thirdX {a b : F} (P Q : Affine a b) (m : F) : F :=
  m ^ 2 - P.x - Q.x

private def lineAt {a b : F} (P : Affine a b) (m z : F) : F :=
  P.y + m * (z - P.x)

private theorem Chord.factorAt {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) (z : F) :
    z ^ 3 + a * z + b - lineAt P m z ^ 2 =
      (z - P.x) * (z - Q.x) * (z - thirdX P Q m) := by
  unfold thirdX lineAt
  have hp := P.onCurve
  have hl := h.line
  have hc := h.coeff
  have he : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
    grobner
  -- Eliminating the curve coefficients keeps the polynomial identity small.
  have hb : b = P.y ^ 2 - P.x ^ 3 - a * P.x := by grobner
  simp only [hb, he]
  clear hp hl hc he hb
  grobner

private def third {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) : Affine a b :=
  ⟨thirdX P Q m, -lineAt P m (thirdX P Q m), by
    have hf := h.factorAt (thirdX P Q m)
    grobner⟩

@[local simp] private theorem third_x {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : (third h).x = thirdX P Q m := rfl

@[local simp] private theorem third_y {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : (third h).y = -lineAt P m (thirdX P Q m) := rfl

private theorem third_symm {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : third h.symm = third h := by
  have hl := h.line
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt] <;> grobner

private theorem Chord.reflect {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) : Chord (third h) P.flip (-m) := by
  have hl := h.line
  have hc := h.coeff
  constructor <;> simp only [third_x, third_y, Affine.flip_x, Affine.flip_y, thirdX, lineAt]
  · grobner
  · have ha : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
      grobner
    simp only [ha]
    clear hl hc ha
    grobner

private theorem third_reflect {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    third h.reflect = Q := by
  have hl := h.line
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt, Affine.flip_x] <;> grobner

private theorem third_flip {a b : F} {P Q : Affine a b} {m : F} (h : Chord P Q m) :
    third h.flip = (third h).flip := by
  apply Affine.ext <;> simp only [third_x, third_y, thirdX, lineAt, Affine.flip_x, Affine.flip_y] <;>
    grobner

private theorem third_ne_left {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q : Affine a b} {m : F} (h : Chord P Q m) : third h ≠ P := by
  intro he
  have hx := congrArg Affine.x he
  have hy := congrArg Affine.y he
  have hc := h.reflect.coeff
  simp only [third_x, third_y, thirdX, lineAt] at hx hy
  rw [he] at hc
  simp only [Affine.flip_x, Affine.flip_y] at hc
  have hz : 2 * P.y = 0 := by grobner
  have hy₀ := (Field.of_mul_eq_zero hz).resolve_left h₂
  have ha : a = -(3 * P.x ^ 2) := by grobner
  have hp := P.onCurve
  have hb : b = 2 * P.x ^ 3 := by grobner
  apply hd
  simp only [ha, hb]
  clear hx hy hc hz hy₀ ha hp hb
  grobner


private abbrev Point {F : Type} [Field F] (a b : F) := Option (Affine a b)

private def opp {a b : F} (P : Point a b) : Point a b := P.map Affine.flip

open Classical in
private noncomputable def add {a b : F} (h₂ : (2 : F) ≠ 0) :
    Point a b → Point a b → Point a b
  | none, Q => Q
  | some P, none => some P
  | some P, some Q =>
    if hn : Q = P.flip then none else some (third (Affine.chord h₂ hn))

@[local simp] private theorem add_none_left {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ none P = P := rfl

@[local simp] private theorem add_none_right {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ P none = P := by cases P <;> rfl

private theorem add_chord {a b : F} (h₂ : (2 : F) ≠ 0)
    {P Q : Affine a b} {m : F} (hn : Q ≠ P.flip) (h : Chord P Q m) :
    add h₂ (some P) (some Q) = some (third h) := by
  simp only [add, dite_eq_right hn]
  cases h.slope_eq h₂ hn
  rfl

@[local simp] private theorem opp_opp {a b : F} (P : Point a b) : opp (opp P) = P := by
  cases P <;> simp [opp]

@[local simp] private theorem add_opp {a b : F} (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    add h₂ P (opp P) = none := by
  cases P <;> simp [opp, add]

private theorem flip_ne {a b : F} {P Q : Affine a b} (h : Q ≠ P.flip) :
    P ≠ Q.flip := fun e => h (by simpa using (congrArg Affine.flip e).symm)

private theorem add_comm {a b : F} (h₂ : (2 : F) ≠ 0) (P Q : Point a b) :
    add h₂ P Q = add h₂ Q P := by
  cases P with
  | none => simp
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [add]
      · have ch := Affine.chord h₂ h
        rw [add_chord h₂ h ch, add_chord h₂ (flip_ne h) ch.symm, third_symm]

private theorem opp_add {a b : F} (h₂ : (2 : F) ≠ 0) (P Q : Point a b) :
    opp (add h₂ P Q) = add h₂ (opp P) (opp Q) := by
  cases P with
  | none => simp [opp]
  | some P =>
    cases Q with
    | none => simp [opp]
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [opp, add]
      · have h' : Q.flip ≠ P.flip.flip := by simpa using Ne.symm (flip_ne h)
        have ch := Affine.chord h₂ h
        change opp (add h₂ (some P) (some Q)) = add h₂ (some P.flip) (some Q.flip)
        rw [add_chord h₂ h ch, add_chord h₂ h' ch.flip, third_flip]
        rfl

private theorem add_cancel {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P Q : Point a b) : add h₂ (add h₂ P Q) (opp P) = Q := by
  cases P with
  | none => simp [opp]
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      by_cases h : Q = P.flip
      · subst Q; simp [opp, add]
      · have ch := Affine.chord h₂ h
        have h' : P.flip ≠ (third ch).flip := by
          intro e
          exact third_ne_left h₂ hd ch (by simpa using (congrArg Affine.flip e).symm)
        change add h₂ (add h₂ (some P) (some Q)) (some P.flip) = some Q
        rw [add_chord h₂ h ch, add_chord h₂ h' ch.reflect, third_reflect]

private theorem add_to_opp {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q R : Point a b} (h : add h₂ P Q = opp R) : add h₂ R Q = opp P := by
  have he : add h₂ (add h₂ Q P) (opp Q) = P := add_cancel h₂ hd Q P
  rw [add_comm h₂ Q P, h, ← opp_opp Q, ← opp_add] at he
  simpa using congrArg opp he

private theorem Chord.derivativeAt {a b : F} {P Q : Affine a b} {m : F}
    (h : Chord P Q m) (z : F) :
    3 * z ^ 2 + a - 2 * m * lineAt P m z =
      (z - Q.x) * (z - (third h).x) + (z - P.x) * (z - (third h).x) +
        (z - P.x) * (z - Q.x) := by
  have hl := h.line
  have hc := h.coeff
  have ha : a = m * (2 * P.y + m * (Q.x - P.x)) - P.x ^ 2 - P.x * Q.x - Q.x ^ 2 := by
    grobner
  simp only [lineAt, third_x, thirdX, ha]
  clear hl hc ha
  grobner

/-- The relation between the three slopes used to compare the two orders of
addition. When an abscissa is repeated, the corresponding factor is supplied
by the derivative of the chord polynomial. -/
private theorem slope_relation {a b : F} (h₂ : (2 : F) ≠ 0)
    (hd : 4*a^3 + 27*b^2 ≠ 0) {P Q R : Affine a b} {m l k : F}
    (h : Chord P Q m) (hqr : Chord Q R l) (hsr : Chord (third h) R k) :
    (l - m) * (m + k) = R.x - P.x := by
  let S := third h
  let L := lineAt P m R.x
  have h₁ := h.line
  have h₂' := hqr.line
  have h₃ := hsr.line
  change R.y - S.y = k * (R.x - S.x) at h₃
  have hS : S.y = -lineAt P m S.x := rfl
  have hminus : R.y - L = (l - m) * (R.x - Q.x) := by
    dsimp only [L, lineAt]
    grobner
  have hplus : R.y + L = (m + k) * (R.x - S.x) := by
    dsimp only [L, lineAt] at hS ⊢
    grobner
  clear h₁ h₂' h₃ hS
  by_cases hq : R.x = Q.x
  · have hy : R.y = Q.y := by
      have he := hqr.line
      rw [hq] at he
      grobner
    have hs : R.x ≠ S.x := by
      intro eq
      have hy' : R.y = S.y := by
        have he := hsr.line
        change R.y - S.y = k * (R.x - S.x) at he
        rw [eq] at he
        grobner
      have bad : S = Q := Affine.ext (eq.symm.trans hq) (hy'.symm.trans hy)
      exact third_ne_left h₂ hd h.symm ((third_symm h).trans bad)
    have hder := h.derivativeAt R.x
    change 3 * R.x ^ 2 + a - 2 * m * L =
      (R.x - Q.x) * (R.x - S.x) + (R.x - P.x) * (R.x - S.x) +
        (R.x - P.x) * (R.x - Q.x) at hder
    have hcoef := hqr.coeff
    have hleft : (l - m) * (2 * R.y) = (R.x - P.x) * (R.x - S.x) := by
      have hL : L = R.y := by grobner
      rw [hL, ← hq] at hder
      rw [← hq, ← hy] at hcoef
      clear hminus hplus hL
      grobner
    have hright : 2 * R.y = (m + k) * (R.x - S.x) := by
      have hL : L = R.y := by grobner
      rw [hL] at hplus
      grobner
    apply mul_cancel₀ (sub_ne₀ hs)
    rw [show (R.x - S.x) * ((l - m) * (m + k)) = (l - m) * ((m + k) * (R.x - S.x)) by grobner,
      ← hright, hleft, CommSemiring.mul_comm]
  · by_cases hs : R.x = S.x
    · have hy : R.y = S.y := by
        have he := hsr.line
        change R.y - S.y = k * (R.x - S.x) at he
        rw [hs] at he
        grobner
      have hder := h.derivativeAt R.x
      change 3 * R.x ^ 2 + a - 2 * m * L =
        (R.x - Q.x) * (R.x - S.x) + (R.x - P.x) * (R.x - S.x) +
          (R.x - P.x) * (R.x - Q.x) at hder
      have hcoef := hsr.coeff
      change S.x ^ 2 + S.x * R.x + R.x ^ 2 + a = k * (S.y + R.y) at hcoef
      have hleft : (m + k) * (2 * R.y) = (R.x - P.x) * (R.x - Q.x) := by
        have hL : L = -R.y := by grobner
        rw [hL, ← hs] at hder
        rw [← hs, ← hy] at hcoef
        clear hminus hplus hL
        grobner
      have hright : 2 * R.y = (l - m) * (R.x - Q.x) := by
        have hL : L = -R.y := by grobner
        rw [hL] at hminus
        grobner
      apply mul_cancel₀ (sub_ne₀ hq)
      rw [show (R.x - Q.x) * ((l - m) * (m + k)) = (m + k) * ((l - m) * (R.x - Q.x)) by grobner,
        ← hright, hleft, CommSemiring.mul_comm]
    · have hf := h.factorAt R.x
      change R.x ^ 3 + a * R.x + b - L ^ 2 =
        (R.x - P.x) * (R.x - Q.x) * (R.x - S.x) at hf
      rw [← R.onCurve] at hf
      apply mul_cancel₀ (mul_ne₀ (sub_ne₀ hq) (sub_ne₀ hs))
      calc
        _ = (R.y - L) * (R.y + L) := by rw [hminus, hplus]; grobner
        _ = _ := by
          rw [show (R.y - L) * (R.y + L) = R.y ^ 2 - L ^ 2 by grobner, hf]
          grobner

private theorem third_assoc {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {P Q R : Affine a b} (hx : R.x ≠ P.x) {m l k j : F}
    (hpq : Chord P Q m) (hrq : Chord R Q l)
    (hsr : Chord (third hpq) R k) (htp : Chord (third hrq) P j) :
    third hsr.symm = third htp.symm := by
  have h₁ := slope_relation h₂ hd hpq hrq.symm hsr
  have h₂' := slope_relation h₂ hd hrq hpq.symm htp
  have hm : l - m ≠ 0 := by
    intro hm
    apply sub_ne₀ hx
    rw [← h₁, hm, Semiring.zero_mul]
  have hu : m + k = l + j := by
    apply mul_cancel₀ hm
    grobner
  let u := m + k
  have hk : k = u - m := by dsimp [u]; grobner
  have hj : j = u - l := by dsimp [u]; grobner
  change (l - m) * u = R.x - P.x at h₁
  clear h₂' hu hm
  have hl := hpq.line
  have hr := hrq.line
  have x₁ : (third hsr.symm).x = P.x + Q.x - R.x + u^2 - 2*u*m := by
    simp only [third_x, thirdX, hk]
    grobner
  have x₂ : (third htp.symm).x = R.x + Q.x - P.x + u^2 - 2*u*l := by
    simp only [third_x, thirdX, hj]
    grobner
  have eqX : (third hsr.symm).x = (third htp.symm).x := by
    rw [x₁, x₂]
    grobner
  apply Affine.ext eqX
  change -lineAt R k (third hsr.symm).x = -lineAt P j (third htp.symm).x
  rw [← eqX, x₁]
  simp only [lineAt, hk, hj]
  grobner

private theorem add_assoc {a b : F} (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P Q R : Point a b) : add h₂ (add h₂ P Q) R = add h₂ P (add h₂ Q R) := by
  cases P with
  | none => simp
  | some P =>
    cases Q with
    | none => simp
    | some Q =>
      cases R with
      | none => simp
      | some R =>
        by_cases hx : R.x = P.x
        · rcases Affine.eq_or_flip hx with rfl | rfl
          · rw [add_comm h₂ (some Q) (some R), add_comm h₂ (add h₂ (some R) (some Q))]
          · change add h₂ (add h₂ (some P) (some Q)) (opp (some P)) =
              add h₂ (some P) (add h₂ (some Q) (opp (some P)))
            rw [add_cancel h₂ hd, add_comm h₂ (some P), add_comm h₂ (some Q) (opp (some P))]
            simpa using (add_cancel h₂ hd (opp (some P)) (some Q)).symm
        · by_cases hpq : Q = P.flip
          · subst Q
            change add h₂ (add h₂ (some P) (opp (some P))) (some R) =
              add h₂ (some P) (add h₂ (opp (some P)) (some R))
            rw [add_opp, add_none_left]
            rw [add_comm h₂ (some P)]
            simpa using (add_cancel h₂ hd (opp (some P)) (some R)).symm
          · by_cases hrq : Q = R.flip
            · subst Q
              change add h₂ (add h₂ (some P) (opp (some R))) (some R) =
                add h₂ (some P) (add h₂ (opp (some R)) (some R))
              rw [add_comm h₂ (opp (some R)) (some R), add_opp, add_none_right,
                add_comm h₂ (some P)]
              simpa using add_cancel h₂ hd (opp (some R)) (some P)
            · by_cases hn : add h₂ (some P) (some Q) = opp (some R)
              · have h' := add_to_opp h₂ hd hn
                rw [hn, add_comm h₂ (some Q), h', add_comm h₂ (opp (some R))]
                simp
              · by_cases hn' : add h₂ (some R) (some Q) = opp (some P)
                · exact False.elim (hn (add_to_opp h₂ hd hn'))
                · have hPQ := Affine.chord h₂ hpq
                  have hRQ := Affine.chord h₂ hrq
                  rw [add_chord h₂ hpq hPQ] at hn ⊢
                  rw [add_comm h₂ (some Q) (some R), add_chord h₂ hrq hRQ]
                  rw [add_chord h₂ hrq hRQ] at hn'
                  have hs : R ≠ (third hPQ).flip :=
                    flip_ne (fun e => hn (congrArg some e))
                  have ht : P ≠ (third hRQ).flip :=
                    flip_ne (fun e => hn' (congrArg some e))
                  have hSR := Affine.chord h₂ hs
                  have hTP := Affine.chord h₂ ht
                  rw [add_comm h₂ (some (third hPQ)), add_chord h₂ (flip_ne hs) hSR.symm,
                    add_chord h₂ (flip_ne ht) hTP.symm]
                  exact congrArg some (third_assoc h₂ hd hx hPQ hRQ hSR hTP)

end Curve

attribute [local simp] add_none_left add_none_right add_opp opp_opp Affine.flip_flip

section Order

variable {F : Type} [Field F] {a b : F}

private noncomputable def multiple (h₂ : (2 : F) ≠ 0) (P : Point a b) : Nat → Point a b
  | 0 => none
  | k + 1 => add h₂ (multiple h₂ P k) P

@[local simp] private theorem multiple_none (h₂ : (2 : F) ≠ 0) (k : Nat) :
    multiple h₂ (none : Point a b) k = none := by
  induction k <;> simp [multiple, *]

@[local simp] private theorem multiple_one (h₂ : (2 : F) ≠ 0) (P : Point a b) :
    multiple h₂ P 1 = P := rfl

private theorem multiple_add (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P : Point a b) (i j : Nat) :
    multiple h₂ P (i + j) = add h₂ (multiple h₂ P i) (multiple h₂ P j) := by
  induction j with
  | zero => simp [multiple]
  | succ j ih => rw [Nat.add_succ]; simp only [multiple, ih, add_assoc h₂ hd]

private theorem multiple_mul (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    (P : Point a b) (i j : Nat) :
    multiple h₂ P (i * j) = multiple h₂ (multiple h₂ P j) i := by
  induction i with
  | zero => simp [multiple]
  | succ i ih => rw [Nat.succ_mul, multiple_add h₂ hd, ih, multiple]

private theorem least {P : Nat → Prop} {n : Nat} (hn : P n) :
    ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : ∃ i, i < n ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨n, hn, fun i hi => Nat.le_of_not_gt (fun hn => h ⟨i, hn, hi⟩)⟩

private theorem multiple_injective (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {Q : Affine a b} {r : Nat} (hr : Prime r) (htor : multiple h₂ (some Q) r = none)
    {i j : Nat} (hi : i < j) (hj : j < r) :
    multiple h₂ (some Q) i ≠ multiple h₂ (some Q) j := by
  let P : Point a b := some Q
  obtain ⟨t, ⟨ht, hzero⟩, hmin⟩ :=
    least (P := fun k => 0 < k ∧ multiple h₂ P k = none) ⟨by have := hr.1; omega, htor⟩
  have hrem : multiple h₂ P (r % t) = none := by
    calc
      _ = add h₂ (multiple h₂ P (r % t)) none := (add_none_right ..).symm
      _ = multiple h₂ P (r % t + (r / t) * t) := by
        rw [multiple_add h₂ hd, multiple_mul h₂ hd, hzero, multiple_none]
      _ = none := by rw [Nat.mul_comm (r / t), Nat.mod_add_div]; exact htor
  have hdiv : t ∣ r := by
    apply Nat.dvd_of_mod_eq_zero
    by_cases h : r % t = 0
    · exact h
    · have := Nat.mod_lt r ht
      have := hmin (r % t) ⟨by omega, hrem⟩
      omega
  have ht₁ : 1 < t := by
    by_cases h : t = 1
    · rw [h, multiple_one] at hzero
      change some Q = none at hzero
      contradiction
    · omega
  have heq : t = r := by
    have hrpos := Nat.zero_lt_of_lt hr.1
    have := Nat.le_of_dvd hrpos hdiv
    exact Nat.le_antisymm this (Nat.le_of_not_gt (fun h => hr.2 t ht₁ h hdiv))
  intro he
  change multiple h₂ P i = multiple h₂ P j at he
  have e := congrArg (fun v => add h₂ v (multiple h₂ P (r - j))) he
  rw [← multiple_add h₂ hd, ← multiple_add h₂ hd, show j + (r - j) = r by omega, htor] at e
  have bad := hmin (i + (r - j)) ⟨by omega, e⟩
  omega

/-- One bit distinguishes the two possible ordinates above an abscissa. -/
private def pointCode (rank : F → Nat) : Point a b → Nat
  | none => 0
  | some P => 1 + 2 * rank P.x + (if rank P.y ≤ rank (-P.y) then 0 else 1)

private theorem pointCode_lt {rank : F → Nat} {p : Nat} (hb : ∀ x, rank x < p)
    (P : Point a b) : pointCode rank P < 2*p + 1 := by
  cases P with
  | none => simp [pointCode]
  | some P =>
    have := hb P.x
    change 1 + 2 * rank P.x + (if rank P.y ≤ rank (-P.y) then 0 else 1) < 2 * p + 1
    split <;> omega

private theorem pointCode_injective {rank : F → Nat}
    (hi : ∀ {x y}, rank x = rank y → x = y) {P Q : Point a b}
    (h : pointCode rank P = pointCode rank Q) : P = Q := by
  cases P <;> cases Q
  · rfl
  · simp only [pointCode] at h
    omega
  · simp only [pointCode] at h
    omega
  · rename_i P Q
    simp only [pointCode] at h
    have hx : P.x = Q.x := hi (by split at h <;> split at h <;> omega)
    rcases Affine.eq_or_flip hx with rfl | hf
    · rfl
    · subst P
      simp only [Affine.flip_x, Affine.flip_y, AddCommGroup.neg_neg] at h
      have eq : rank Q.y = rank (-Q.y) := by split at h <;> split at h <;> omega
      exact congrArg some (Affine.ext rfl (hi eq).symm)

private theorem order_bound (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {p r : Nat} (rank : F → Nat) (hb : ∀ x, rank x < p)
    (hi : ∀ {x y}, rank x = rank y → x = y)
    (hr : Prime r) {Q : Affine a b} (htor : multiple h₂ (some Q) r = none) :
    r ≤ 2*p + 1 := by
  let codes := (List.range r).map (fun i => pointCode rank (multiple h₂ (some Q) i))
  have hn : codes.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hj₁ hj₂ hlt he
    simp only [codes, List.length_map, List.length_range] at hj₂
    simp only [codes, List.getElem_map, List.getElem_range] at he
    exact multiple_injective h₂ hd hr htor hlt hj₂ (pointCode_injective hi he)
  have hs : codes ⊆ List.range (2*p+1) := by
    intro v hv
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hv
    exact List.mem_range.mpr (pointCode_lt hb _)
  simpa [codes] using hn.length_le_of_subset hs

end Order

attribute [local simp] multiple_one

/-! The verifier uses Jacobian coordinates, with affine values represented by
`X = x Z²` and `Y = y Z³`. Each output denominator contains the input
denominators and the chord or tangent denominator as factors. -/

private structure Coordinates (F : Type) where
  x : F
  y : F
  z : F

private def finishAdd {F : Type} [CommRing F] (x₁ y₁ x₂ z num den : F) :
    Coordinates F :=
  let denSq := den * den
  let x := num * num - (x₁ + x₂) * denSq
  ⟨x, num * (x₁ * denSq - x) - y₁ * (denSq * den), z * den⟩

private def double {F : Type} [CommRing F] (a : F) (P : Coordinates F) : Coordinates F :=
  finishAdd P.x P.y P.x P.z (3 * P.x ^ 2 + a * P.z ^ 4) (2 * P.y)

private def secant {F : Type} [CommRing F] (P Q : Coordinates F) : Coordinates F :=
  let x₁ := P.x * Q.z ^ 2
  let y₁ := P.y * Q.z ^ 3
  let x₂ := Q.x * P.z ^ 2
  let y₂ := Q.y * P.z ^ 3
  finishAdd x₁ y₁ x₂ (P.z * Q.z) (y₂ - y₁) (x₂ - x₁)

/-- Positive scalar multiplication. A zero output denominator is rejected by
the caller. The recursion consumes one bit of the scalar at each step. -/
private def multiply {F : Type} [CommRing F] (a : F) (P : Coordinates F) :
    Nat → Nat → Coordinates F
  | 0, _ => ⟨0, 0, 0⟩
  | fuel + 1, k =>
    if k = 1 then P
    else
      let T := double a (multiply a P fuel (k / 2))
      if k % 2 = 0 then T else secant T P

/-- Evaluate the polynomial formulas over the integers before reducing the
three outputs. This removes repeated reductions of the intermediate products. -/
private def liftCoords {n : Nat} (P : Coordinates (Fin n)) : Coordinates Int :=
  ⟨P.x.val, P.y.val, P.z.val⟩

private def castCoords {n : Nat} [NeZero n] (P : Coordinates Int) : Coordinates (Fin n) :=
  ⟨Fin.intCast P.x, Fin.intCast P.y, Fin.intCast P.z⟩

private def rawDouble {n : Nat} [NeZero n] (a : Fin n) (P : Coordinates (Fin n)) :
    Coordinates (Fin n) :=
  castCoords (double (a.val : Int) (liftCoords P))

private def rawSecant {n : Nat} [NeZero n] (P Q : Coordinates (Fin n)) : Coordinates (Fin n) :=
  castCoords (secant (liftCoords P) (liftCoords Q))

open Fin.NatCast Fin.IntCast in
private theorem cast_lift {n : Nat} [NeZero n] (x : Fin n) :
    ((x.val : Int) : Fin n) = x := by
  rw [Ring.intCast_natCast]
  exact Fin.ofNat_val_eq_self x

open Fin.NatCast Fin.IntCast in
private theorem rawDouble_eq {n : Nat} [NeZero n] (a : Fin n) (P : Coordinates (Fin n)) :
    rawDouble a P = double a P := by
  simp only [rawDouble, castCoords, double, finishAdd, liftCoords]
  change Coordinates.mk
    ((Int.cast _) : Fin n) (Int.cast _) (Int.cast _) = _
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, cast_lift]
  rfl

open Fin.NatCast Fin.IntCast in
private theorem rawSecant_eq {n : Nat} [NeZero n] (P Q : Coordinates (Fin n)) :
    rawSecant P Q = secant P Q := by
  simp only [rawSecant, castCoords, secant, finishAdd, liftCoords]
  change Coordinates.mk
    ((Int.cast _) : Fin n) (Int.cast _) (Int.cast _) = _
  simp only [Ring.intCast_add, Ring.intCast_sub, Ring.intCast_mul, Ring.intCast_pow, cast_lift]

/-- Splitting on the residue forces it to a numeral during kernel reduction. -/
private def strictFin {n : Nat} {α : Type} (x : Fin n) (f : Fin n → α) : α :=
  match x with
  | ⟨0, h⟩ => f ⟨0, h⟩
  | ⟨k + 1, h⟩ => f ⟨k + 1, h⟩

private def forcePoint {n : Nat} {α : Type} (P : Coordinates (Fin n))
    (f : Coordinates (Fin n) → α) : α :=
  strictFin P.x fun x => strictFin P.y fun y => strictFin P.z fun z => f ⟨x, y, z⟩

/-- Compute each Jacobian point before passing it to the next bit, so kernel
reduction does not recompute earlier points for each coordinate projection. -/
private def multiplyWith {n : Nat} [NeZero n] {α : Type} (a : Fin n) (P : Coordinates (Fin n)) :
    Nat → Nat → (Coordinates (Fin n) → α) → α
  | 0, _, f => f ⟨0, 0, 0⟩
  | fuel + 1, k, f =>
    if k = 1 then f P else
      multiplyWith a P fuel (k / 2) fun T =>
        forcePoint (rawDouble a T) fun D =>
          if k % 2 = 0 then f D else forcePoint (rawSecant D P) f

private theorem strictFin_eq {n : Nat} {α : Type} (x : Fin n) (f : Fin n → α) :
    strictFin x f = f x := by
  obtain ⟨k, hk⟩ := x
  cases k <;> rfl

private theorem forcePoint_eq {n : Nat} {α : Type} (P : Coordinates (Fin n))
    (f : Coordinates (Fin n) → α) : forcePoint P f = f P := by
  cases P
  simp only [forcePoint, strictFin_eq]

private theorem multiplyWith_eq {n : Nat} [NeZero n] {α : Type}
    (a : Fin n) (P : Coordinates (Fin n)) (fuel k : Nat) (f : Coordinates (Fin n) → α) :
    multiplyWith a P fuel k f = f (multiply a P fuel k) := by
  induction fuel generalizing k f with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k = 1
    · simp only [multiplyWith, multiply, ite_eq_left hk]
    · simp only [multiplyWith, multiply, ite_eq_right hk, ih, forcePoint_eq, rawDouble_eq, rawSecant_eq]
      split <;> rfl

private structure Step where
  n : Nat
  a : Nat
  b : Nat
  x : Nat
  y : Nat
  s : Nat
  r : Nat
  zInv : Nat

/-- The inverse witness certifies both output denominators are units. The
last two comparisons check that the output points are negatives. -/
private def Step.check (c : Step) : Bool :=
  if hn : 5 ≤ c.n then
    letI : NeZero c.n := ⟨by omega⟩
    let a := Fin.ofNat c.n c.a
    let P : Coordinates (Fin c.n) := ⟨Fin.ofNat c.n c.x, Fin.ofNat c.n c.y, 1⟩
    multiplyWith a P (c.s.log2 + 1) c.s fun Q =>
    multiplyWith a Q ((c.r - 1).log2 + 1) (c.r - 1) fun R =>
    c.n.gcd 6 == 1 && c.a < c.n && c.b < c.n &&
    (4 * c.a ^ 3 + 27 * c.b ^ 2).gcd c.n == 1 &&
    P.y ^ 2 == P.x ^ 3 + a * P.x + Fin.ofNat c.n c.b &&
    0 < c.s && 4 * c.n < (c.r - 1) ^ 2 &&
    Q.z * R.z * Fin.ofNat c.n c.zInv == 1 &&
    R.x * Q.z ^ 2 == Q.x * R.z ^ 2 &&
    R.y * Q.z ^ 3 + Q.y * R.z ^ 3 == 0
  else false

private def bezout : Nat → Nat → Nat → Int × Int
  | 0, _, _ => (0, 1)
  | fuel + 1, a, b =>
    if a = 0 then (0, 1)
    else
      let (u, v) := bezout fuel (b % a) a
      (v - (b / a : Nat) * u, u)

private theorem bezout_spec (fuel a b : Nat) (hf : a ≤ fuel) :
    (a : Int) * (bezout fuel a b).1 + (b : Int) * (bezout fuel a b).2 = (a.gcd b : Nat) := by
  induction fuel generalizing a b with
  | zero =>
    have ha : a = 0 := by omega
    subst a
    simp [bezout]
  | succ fuel ih =>
    by_cases ha : a = 0
    · subst a
      simp [bezout]
    · have hlt := Nat.mod_lt b (Nat.pos_of_ne_zero ha)
      have he := ih (b % a) a (by omega)
      have hmod := congrArg Int.ofNat (Nat.mod_add_div b a)
      change ((b % a + a * (b / a) : Nat) : Int) = (b : Int) at hmod
      rw [Int.natCast_add, Int.natCast_mul] at hmod
      rw [Nat.gcd_rec a b]
      simp only [bezout, ite_eq_right ha]
      rcases hb : bezout fuel (b % a) a with ⟨u, v⟩
      rw [hb] at he
      dsimp only at he ⊢
      grobner

private theorem prime_gcd {p a : Nat} (hp : Prime p) (h : ¬ p ∣ a) : a.gcd p = 1 := by
  apply Nat.gcd_eq_one_iff.mpr
  intro k hka hkp
  have kp := Nat.le_of_dvd (by have := hp.1; omega) hkp
  have hk : 0 < k := by
    by_cases hz : k = 0
    · subst k
      have := Nat.eq_zero_of_zero_dvd hkp
      have := hp.1
      omega
    · omega
  by_cases he : k = p
  · subst k
    exact False.elim (h hka)
  · by_cases h₁ : k = 1
    · exact h₁
    · exact False.elim (hp.2 k (by omega) (by omega) hkp)

open Fin.NatCast Fin.IntCast

private def finInv {p : Nat} [NeZero p] (u : Fin p) : Fin p :=
  Fin.intCast (bezout u.val u.val p).1

private theorem finInv_zero {p : Nat} [NeZero p] : finInv (0 : Fin p) = 0 := by
  change Fin.intCast (bezout 0 0 p).1 = 0
  rfl

private theorem fin_zero_ne_one {p : Nat} [NeZero p] (hp : 1 < p) : (0 : Fin p) ≠ 1 := by
  intro h
  have hv := congrArg Fin.val h
  change 0 = 1 % p at hv
  rw [Nat.mod_eq_of_lt hp] at hv
  contradiction

private theorem fin_mul_inv {p : Nat} [NeZero p] (hp : Prime p) {u : Fin p} (h : u ≠ 0) :
    u * finInv u = 1 := by
  have hdiv : ¬ p ∣ u.val := by
    intro hd
    have hz := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.mod_eq_of_lt u.isLt] at hz
    exact h (Fin.ext hz)
  have he := bezout_spec u.val u.val p (Nat.le_refl _)
  rw [prime_gcd hp hdiv] at he
  have hr := congrArg (fun i : Int => (i : Fin p)) he
  simp only [Ring.intCast_add, Ring.intCast_mul, Ring.intCast_natCast, Semiring.natCast_one] at hr
  have hself : (p : Fin p) = 0 := Fin.ext (Nat.mod_self p)
  rw [hself, Semiring.zero_mul, AddCommMonoid.add_zero] at hr
  rw [show (u.val : Fin p) = u from Fin.ofNat_val_eq_self u] at hr
  exact hr

private theorem fin_eq_inv {p : Nat} [NeZero p] (hp : Prime p) {u v : Fin p} (h : u * v = 1) :
    u = finInv v := by
  have hv : v ≠ 0 := by
    intro he
    rw [he, Semiring.mul_zero] at h
    exact fin_zero_ne_one hp.1 h
  have hi := fin_mul_inv hp hv
  grobner

private def finZPow {p : Nat} [NeZero p] (u : Fin p) : Int → Fin p
  | .ofNat k => u ^ k
  | .negSucc k => finInv (u ^ (k + 1))

@[instance_reducible] private def primeField {p : Nat} [NeZero p] (hp : Prime p) : Field (Fin p) where
  inv := finInv
  div u v := u * finInv v
  zpow := ⟨finZPow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := fin_zero_ne_one hp.1
  inv_zero := finInv_zero
  mul_inv_cancel := fin_mul_inv hp
  zpow_zero u := Fin.pow_zero u
  zpow_succ u k := Fin.pow_succ u k
  zpow_neg u := by
    intro k
    cases k with
    | ofNat k =>
      cases k with
      | zero =>
        change u ^ (0 : Nat) = finInv (u ^ (0 : Nat))
        rw [Fin.pow_zero]
        exact fin_eq_inv hp (Semiring.one_mul 1)
      | succ k => rfl
    | negSucc k =>
      change u ^ (k + 1) = finInv (finInv (u ^ (k + 1)))
      generalize u ^ (k + 1) = x
      by_cases hx : x = 0
      · simp only [hx, finInv_zero]
      · exact fin_eq_inv hp (fin_mul_inv hp hx)

private def reduce {n p : Nat} [NeZero p] (x : Fin n) : Fin p := Fin.ofNat p x.val

@[local simp] private theorem reduce_cast {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Nat) : reduce (x : Fin n) = (x : Fin p) :=
  Fin.ext (Nat.mod_mod_of_dvd x hd)

@[local simp] private theorem reduce_add {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x + y) = (reduce x + reduce y : Fin p) := by
  change reduce ((x.val + y.val : Nat) : Fin n) = _
  rw [reduce_cast hd, Semiring.natCast_add]
  rfl

@[local simp] private theorem reduce_mul {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x * y) = (reduce x * reduce y : Fin p) := by
  change reduce ((x.val * y.val : Nat) : Fin n) = _
  rw [reduce_cast hd, Semiring.natCast_mul]
  rfl

@[local simp] private theorem reduce_neg {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Fin n) : reduce (-x) = (-reduce x : Fin p) := by
  have he := reduce_add hd (-x) x
  rw [AddCommGroup.neg_add_cancel] at he
  change (0 : Fin p) = _ at he
  grobner

@[local simp] private theorem reduce_sub {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x y : Fin n) : reduce (x - y) = (reduce x - reduce y : Fin p) := by
  rw [AddCommGroup.sub_eq_add_neg, AddCommGroup.sub_eq_add_neg, reduce_add hd, reduce_neg hd]

@[local simp] private theorem reduce_pow {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (x : Fin n) (k : Nat) : reduce (x ^ k) = ((reduce x : Fin p) ^ k) := by
  induction k with
  | zero =>
    simp only [Semiring.pow_zero]
    exact reduce_cast hd 1
  | succ k ih =>
    rw [Semiring.pow_succ, Semiring.pow_succ, reduce_mul hd, ih]

private theorem coprime_nonzero {n p m : Nat} [NeZero p] (hp : 1 < p) (hd : p ∣ n)
    (hg : m.gcd n = 1) : (m : Fin p) ≠ 0 := by
  intro h
  have hm : p ∣ m := Nat.dvd_of_mod_eq_zero (congrArg Fin.val h)
  have h1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hm hd
  have := Nat.le_of_dvd (by decide : 0 < 1) h1
  omega

private theorem factor_ge_five {n p : Nat} (hp : Prime p) (hd : p ∣ n)
    (hg : n.gcd 6 = 1) : 5 ≤ p := by
  have hn : ¬ p ∣ 6 := by
    intro h
    have h1 : p ∣ 1 := hg ▸ Nat.dvd_gcd hd h
    have := Nat.le_of_dvd (by decide : 0 < 1) h1
    have := hp.1
    omega
  rcases (show p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p by have := hp.1; omega) with
    rfl | rfl | rfl | h
  · exact False.elim (hn (by decide))
  · exact False.elim (hn (by decide))
  · exact False.elim (hp.2 2 (by decide) (by decide) (by decide))
  · exact h

@[local simp] private theorem reduce_ofNat {n p : Nat} [NeZero n] [NeZero p]
    (hd : p ∣ n) (k : Nat) :
    reduce (OfNat.ofNat k : Fin n) = (OfNat.ofNat k : Fin p) :=
  reduce_cast hd k

section ProjectiveSound

variable {F : Type} [Field F] {a b : F}

private def Represents (U : Coordinates F) (T : Point a b) : Prop :=
  ∃ P : Affine a b, T = some P ∧ U.x = P.x * U.z ^ 2 ∧ U.y = P.y * U.z ^ 3

private theorem finish_sound {P Q : Affine a b} {m x₁ y₁ x₂ z num den : F}
    (h₂ : (2 : F) ≠ 0) (hn : Q ≠ P.flip) (h : Chord P Q m)
    (hx₁ : x₁ = P.x * z ^ 2) (hy₁ : y₁ = P.y * z ^ 3) (hx₂ : x₂ = Q.x * z ^ 2)
    (hm : num = m * den * z) :
    Represents (finishAdd x₁ y₁ x₂ z num den) (add h₂ (some P) (some Q)) := by
  refine ⟨third h, add_chord h₂ hn h, ?_, ?_⟩
  · simp only [finishAdd, third_x, thirdX, hx₁, hx₂, hm]
    clear h₂ hn h hy₁ hx₁ hx₂ hm
    grobner
  · simp only [finishAdd, third_y, thirdX, lineAt, hx₁, hy₁, hx₂, hm]
    clear h₂ hn h hx₁ hy₁ hx₂ hm
    grobner

private theorem double_sound (h₂ : (2 : F) ≠ 0) {U : Coordinates F} {T : Point a b}
    (hz : (double a U).z ≠ 0) (hU : Represents U T) :
    Represents (double a U) (add h₂ T T) := by
  obtain ⟨P, rfl, hx, hy⟩ := hU
  have hy₀ : P.y ≠ 0 := by
    intro e
    apply hz
    change U.z * (2 * U.y) = 0
    rw [hy, e]
    grobner
  have hn : P ≠ P.flip := by
    intro e
    have e := congrArg Affine.y e
    change P.y = -P.y at e
    have h : 2 * P.y = 0 := by grobner
    exact (Field.of_mul_eq_zero h).elim h₂ hy₀
  have h := Affine.chord h₂ hn
  have hm := h.coeff
  apply finish_sound h₂ hn h hx hy hx
  rw [hx, hy]
  clear hz hx hy hy₀ hn h
  grobner

private theorem secant_sound (h₂ : (2 : F) ≠ 0) {U V : Coordinates F} {T S : Point a b}
    (hz : (secant U V).z ≠ 0) (hU : Represents U T) (hV : Represents V S) :
    Represents (secant U V) (add h₂ T S) := by
  obtain ⟨P, rfl, hx, hy⟩ := hU
  obtain ⟨Q, rfl, hx', hy'⟩ := hV
  have hne : P.x ≠ Q.x := by
    intro e
    apply hz
    change (U.z * V.z) * (V.x * U.z ^ 2 - U.x * V.z ^ 2) = 0
    rw [hx, hx', e]
    grobner
  have hn : Q ≠ P.flip := fun he => hne (congrArg Affine.x he).symm
  have h := Affine.chord h₂ hn
  have hm := h.line
  unfold secant
  apply finish_sound h₂ hn h
  · rw [hx]; clear hx hy hx' hy' hm; grobner
  · rw [hy]; clear hx hy hx' hy' hm; grobner
  · rw [hx']; clear hx hy hx' hy' hm; grobner
  · calc
      _ = (Q.y - P.y) * (U.z * V.z) ^ 3 := by
        rw [hy, hy']
        clear hx hy hx' hy' hm
        grobner
      _ = (P.slope Q) * ((Q.x - P.x) * (U.z * V.z) ^ 2) * (U.z * V.z) := by
        rw [hm]
        clear hx hy hx' hy' hm
        grobner
      _ = _ := by
        congr 2
        rw [hx, hx']
        clear hx hy hx' hy' hm
        grobner

private theorem z_of_double (a : F) {U : Coordinates F} (h : (double a U).z ≠ 0) :
    U.z ≠ 0 := by
  intro hz
  apply h
  change U.z * (2 * U.y) = 0
  rw [hz, Semiring.zero_mul]

private theorem z_of_secant {U V : Coordinates F} (h : (secant U V).z ≠ 0) :
    U.z ≠ 0 := by
  intro hz
  apply h
  change (U.z * V.z) * _ = 0
  rw [hz, Semiring.zero_mul, Semiring.zero_mul]

private theorem multiply_sound (h₂ : (2 : F) ≠ 0) (hd : 4*a^3 + 27*b^2 ≠ 0)
    {U : Coordinates F} {P : Point a b} (hP : Represents U P) (fuel k : Nat)
    (hz : (multiply a U fuel k).z ≠ 0) :
    Represents (multiply a U fuel k) (multiple h₂ P k) := by
  induction fuel generalizing k with
  | zero => exact False.elim (hz rfl)
  | succ fuel ih =>
    unfold multiply at hz ⊢
    by_cases hk : k = 1
    · rw [ite_eq_left hk, hk, multiple_one]
      exact hP
    · rw [ite_eq_right hk] at hz ⊢
      let T := multiply a U fuel (k / 2)
      let D := double a T
      change (if k % 2 = 0 then D else secant D U).z ≠ 0 at hz
      change Represents (if k % 2 = 0 then D else secant D U) _
      by_cases he : k % 2 = 0
      · rw [ite_eq_left he] at hz ⊢
        have ht := double_sound h₂ hz (ih (k / 2) (z_of_double a hz))
        rw [← multiple_add h₂ hd, show k / 2 + k / 2 = k by omega] at ht
        exact ht
      · rw [ite_eq_right he] at hz ⊢
        have hD := z_of_secant hz
        have ht := double_sound h₂ hD (ih (k / 2) (z_of_double a hD))
        rw [← multiple_add h₂ hd] at ht
        have hs := secant_sound h₂ hz ht hP
        rw [show k = k / 2 + k / 2 + 1 by omega, multiple]
        exact hs

end ProjectiveSound

private def reduceCoords {n p : Nat} [NeZero p] (P : Coordinates (Fin n)) :
    Coordinates (Fin p) := ⟨reduce P.x, reduce P.y, reduce P.z⟩

private theorem reduce_finish {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (x₁ y₁ x₂ z num den : Fin n) :
    reduceCoords (finishAdd x₁ y₁ x₂ z num den) =
      finishAdd (reduce x₁ : Fin p) (reduce y₁) (reduce x₂) (reduce z) (reduce num) (reduce den) := by
  simp only [reduceCoords, finishAdd, reduce_mul hd, reduce_sub hd, reduce_add hd]

private theorem reduce_double {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (a : Fin n) (P : Coordinates (Fin n)) :
    reduceCoords (double a P) = double (reduce a : Fin p) (reduceCoords P) := by
  simp only [double, reduce_finish hd, reduce_mul hd, reduce_add hd, reduce_pow hd, reduce_ofNat hd]
  rfl

private theorem reduce_secant {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (P Q : Coordinates (Fin n)) : reduceCoords (secant P Q) =
      (secant (reduceCoords P) (reduceCoords Q) : Coordinates (Fin p)) := by
  simp only [secant, reduce_finish hd, reduce_mul hd, reduce_sub hd, reduce_pow hd]
  rfl

private theorem reduce_multiply {n p : Nat} [NeZero n] [NeZero p] (hd : p ∣ n)
    (a : Fin n) (P : Coordinates (Fin n)) (fuel k : Nat) :
    reduceCoords (multiply a P fuel k) =
      multiply (reduce a : Fin p) (reduceCoords P) fuel k := by
  induction fuel generalizing k with
  | zero => rfl
  | succ fuel ih =>
    by_cases hk : k = 1
    · simp [multiply, hk]
    · by_cases he : k % 2 = 0
      · simp only [multiply, ite_eq_right hk, ite_eq_left he, reduce_double hd, ih]
      · simp only [multiply, ite_eq_right hk, ite_eq_right he, reduce_secant hd, reduce_double hd, ih]

private theorem unit_reduce_nonzero {n p : Nat} [NeZero n] [NeZero p] (hp : 1 < p)
    (hd : p ∣ n) {u v : Fin n} (h : u * v = 1) : (reduce u : Fin p) ≠ 0 := by
  have h := congrArg (reduce (p := p)) h
  simp only [reduce_mul hd, reduce_ofNat hd] at h
  intro hz
  rw [hz, Semiring.zero_mul] at h
  exact fin_zero_ne_one hp h

private theorem Step.sound {c : Step} (hc : c.check = true) (hr : Prime c.r) : Prime c.n := by
  unfold Step.check at hc
  split at hc
  · rename_i hn
    letI : NeZero c.n := ⟨by omega⟩
    let a : Fin c.n := Fin.ofNat c.n c.a
    let b : Fin c.n := Fin.ofNat c.n c.b
    let P : Coordinates (Fin c.n) := ⟨Fin.ofNat c.n c.x, Fin.ofNat c.n c.y, 1⟩
    let Q := multiply a P (c.s.log2 + 1) c.s
    let R := multiply a Q ((c.r - 1).log2 + 1) (c.r - 1)
    simp only [multiplyWith_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hg, _⟩, _⟩, hd⟩, hP⟩, _⟩, hlarge⟩, hz⟩, hx⟩, hy⟩ := hc
    change P.y ^ 2 = P.x ^ 3 + a * P.x + b at hP
    change Q.z * R.z * Fin.ofNat c.n c.zInv = 1 at hz
    change R.x * Q.z ^ 2 = Q.x * R.z ^ 2 at hx
    change R.y * Q.z ^ 3 + Q.y * R.z ^ 3 = 0 at hy
    apply prime_of_large_factors (by omega)
    intro p hp hpn
    letI : NeZero p := ⟨by have := hp.1; omega⟩
    letI := primeField hp
    let A : Fin p := reduce a
    let B : Fin p := reduce b
    have hp₅ := factor_ge_five hp hpn hg
    have h₂ : (2 : Fin p) ≠ 0 := by
      intro he
      have he := congrArg Fin.val he
      change 2 % p = 0 at he
      rw [Nat.mod_eq_of_lt (by omega : 2 < p)] at he
      contradiction
    have hdisc : 4*A^3 + 27*B^2 ≠ 0 := by
      have h := coprime_nonzero hp.1 hpn hd
      change (4*A^3 + 27*B^2 : Fin p) ≠ 0
      have hA : A = (c.a : Fin p) := reduce_cast hpn c.a
      have hB : B = (c.b : Fin p) := reduce_cast hpn c.b
      rw [hA, hB, ← Semiring.natCast_pow, ← Semiring.natCast_pow]
      change ((4 : Nat) : Fin p) * ((c.a ^ 3 : Nat) : Fin p) +
        ((27 : Nat) : Fin p) * ((c.b ^ 2 : Nat) : Fin p) ≠ 0
      rw [← Semiring.natCast_mul, ← Semiring.natCast_mul, ← Semiring.natCast_add]
      exact h
    let U : Coordinates (Fin p) := reduceCoords P
    let V : Coordinates (Fin p) := reduceCoords Q
    let W : Coordinates (Fin p) := reduceCoords R
    have hUz : U.z = 1 := reduce_ofNat hpn 1
    have hU : U.y ^ 2 = U.x ^ 3 + A * U.x + B := by
      change (reduce P.y : Fin p) ^ 2 = reduce P.x ^ 3 + reduce a * reduce P.x + reduce b
      simpa only [reduce_pow hpn, reduce_add hpn, reduce_mul hpn] using
        congrArg (reduce (p := p)) hP
    let T : Affine A B := ⟨U.x, U.y, hU⟩
    have hT : Represents U (some T) := by
      refine ⟨T, rfl, ?_, ?_⟩ <;>
        simp only [T, hUz] <;> grobner
    have hV : V = multiply A U (c.s.log2 + 1) c.s := reduce_multiply hpn _ _ _ _
    have hW : W = multiply A V ((c.r - 1).log2 + 1) (c.r - 1) := reduce_multiply hpn _ _ _ _
    have hVWz : V.z * W.z ≠ 0 := by
      change (reduce Q.z : Fin p) * reduce R.z ≠ 0
      rw [← reduce_mul hpn]
      exact unit_reduce_nonzero hp.1 hpn hz
    have hVz : V.z ≠ 0 := fun hz => hVWz (by rw [hz, Semiring.zero_mul])
    have hWz : W.z ≠ 0 := fun hz => hVWz (by rw [hz, Semiring.mul_zero])
    obtain ⟨G, _, hGx, hGy⟩ :=
      multiply_sound h₂ hdisc hT _ _ (hV ▸ hVz)
    have hGx' : V.x = G.x * V.z ^ 2 := hV.symm ▸ hGx
    have hGy' : V.y = G.y * V.z ^ 3 := hV.symm ▸ hGy
    have hG : Represents V (some G) := ⟨G, rfl, hGx', hGy'⟩
    obtain ⟨H, hH, hHx, hHy⟩ :=
      multiply_sound h₂ hdisc hG _ _ (hW ▸ hWz)
    have hHx' : W.x = H.x * W.z ^ 2 := hW.symm ▸ hHx
    have hHy' : W.y = H.y * W.z ^ 3 := hW.symm ▸ hHy
    have hx' : W.x * V.z ^ 2 = V.x * W.z ^ 2 := by
      change reduce R.x * (reduce Q.z : Fin p) ^ 2 = reduce Q.x * reduce R.z ^ 2
      simpa only [reduce_mul hpn, reduce_pow hpn] using congrArg (reduce (p := p)) hx
    have hy' : W.y * V.z ^ 3 + V.y * W.z ^ 3 = 0 := by
      change reduce R.y * (reduce Q.z : Fin p) ^ 3 + reduce Q.y * reduce R.z ^ 3 = 0
      simpa only [reduce_add hpn, reduce_mul hpn, reduce_pow hpn, reduce_ofNat hpn] using
        congrArg (reduce (p := p)) hy
    have hz₂ : V.z ^ 2 * W.z ^ 2 ≠ 0 :=
      mul_ne₀ (fun h => hVz (Field.of_pow_eq_zero _ _ h))
        (fun h => hWz (Field.of_pow_eq_zero _ _ h))
    have hz₃ : V.z ^ 3 * W.z ^ 3 ≠ 0 :=
      mul_ne₀ (fun h => hVz (Field.of_pow_eq_zero _ _ h))
        (fun h => hWz (Field.of_pow_eq_zero _ _ h))
    have hneg : H = G.flip := by
      apply Affine.ext
      · rw [Affine.flip_x]
        apply mul_cancel₀ hz₂
        rw [hHx', hGx'] at hx'
        clear hGy hHy hGy' hHy' hy'
        grobner
      · rw [Affine.flip_y]
        apply mul_cancel₀ hz₃
        rw [hHy', hGy'] at hy'
        clear hGx hHx hGx' hHx' hx'
        grobner
    have htor : multiple h₂ (some G) c.r = none := by
      have hr' := hr.1
      conv => lhs; arg 3; rw [show c.r = (c.r - 1) + 1 by omega]
      rw [multiple, hH, hneg]
      simpa [opp] using add_opp h₂ (some G.flip)
    have hbound := order_bound h₂ hdisc Fin.val Fin.isLt Fin.ext hr htor
    have hsquare : (c.r - 1)^2 ≤ (2*p)^2 := Nat.pow_le_pow_left (by omega) 2
    have he : (2*p)^2 = 4*(p*p) := by grobner
    rw [he] at hsquare
    omega
  · contradiction

/-- Witnesses found with Cornacchia's algorithm and Hilbert class polynomials
of class number at most eight. The discriminants record how the curves were
found. The kernel checks each curve and its scalar multiplications directly. -/
private def certificate : List Step := [
  -- Discriminant -771.
  ⟨q,
    161961577242705833999619106722157122058515827477318398073724608885609061553397021287795466020300325812459894106773209604048384689880506,
    107974384828470555999746071148104748039010551651545598715816405923739374368931347525196977346866883874973262737848806402698923126587004,
    124136136626359560239364804378897978785970858160839717430575946278082892541610174215639337738670051280886577113660925927338698355423116,
    62496252286797485001339716450518684528258864315097456706326806092337188525895496521899589208717761686817327697537095420106256730723926,
    475515, 382132385043377648733122934023114167982945522584628276858506145537301418293427063504628099532255095317260638668724621658522234857,
    135943318329018391306035186457175596892103893189608758599090725979267956794161407000610240019061481768900630923988902441616291341308886⟩,
  -- Discriminant -748.
  ⟨382132385043377648733122934023114167982945522584628276858506145537301418293427063504628099532255095317260638668724621658522234857,
    306094830276586978737377803258041727686272727537928071165494707892353560486158755072099922146351305383502817873667814706238765656,
    76685758503265436247210890830989762463199977497075955157494423415801900892963482213190581586815838483248332359537002584651765485,
    262985903274902651652741991626259969747223668508543669935349142085805561272451365875802112216358747235574100286160302107761148930,
    175402325053488160597187509437529312205160744030040529053242551017246459916442582110088178856462480896585828447335968015202177088,
    289756, 1318807496802059832179913216717217824593608148182016168288167097751887126806155433300913114283673560734025163241323698799399,
    11866646151530238016906725598866805528257338001658767626217856599196439601895460371631256762720196773793629547667587449764682711⟩,
  -- Discriminant -312.
  ⟨1318807496802059832179913216717217824593608148182016168288167097751887126806155433300913114283673560734025163241323698799399,
    437992369438349902934358952357847903727318235494888855433606912914665172089740474750545338576832505432796793376996380268539,
    291994912958899935289572634905231935818212156996592570289071275276443448059826983167030225717888336955197862251330920179026,
    1076742155647978514844347979172629419482206687431254536107795931080017251558930754149438055118046901525002549735271913455145,
    490572802998764088054800132797734328385256764165328490124222527320844710645551991696927776436663488210455759324608452725307,
    3512602, 375450306297741626344206721033928075140197536806622602927450123834572776413221234164585857088782182713214305289326707,
    145843908910339135474353809533470080083171797991518397139212838905484621748228299358068011719625619604779093196100889823087⟩,
  -- Discriminant -1867.
  ⟨375450306297741626344206721033928075140197536806622602927450123834572776413221234164585857088782182713214305289326707,
    148983167869803069772226006762032679968492997617719154965477672897107301111472081531898766523422735424109988072761779,
    73494121727156884248232435338067548244591484554751338978153522584618809344222363987669736334969586327741882333906803,
    312885319137056675045396753701520731732696098993825056871993083116628332514932395238699702411553534609953145019774069,
    121696822160907752781948716848356569043767532245251359143811322124745601624317095739662023509102073925388702966075773,
    8129901967, 46181406346808120908330101766149386969624886844176457328174850157716185654289419182501847281258791826448779,
    305958850687549339848305238095332700490731092575946955286756580165342252276824660334218077295412089938531235164226253⟩,
  -- Discriminant -939.
  ⟨46181406346808120908330101766149386969624886844176457328174850157716185654289419182501847281258791826448779,
    9557392572984123808274957185616938118646900087878521735632627381508827722699889956466426407955788254847121,
    12743190097312165077699942914155917491529200117171362314176836508678436963599853275288568543941051006462828,
    20960193437287274763689951393043255367951087932680734483816574208016368408097827535085550099435558840554734,
    12826266475718450041682602657508202992838571057117143479904521426786204675252852505704076965648916953769395,
    646036917, 71484160009401012153505310852304415553430187092816643550453679093805614290311550978232291190793327,
    20232945455627731165094175101420582287106458826425054655807334003742563070329626305304392378501509577979669⟩,
  -- Discriminant -892.
  ⟨71484160009401012153505310852304415553430187092816643550453679093805614290311550978232291190793327,
    49754800972757912801857115865410138652690921691696727501799334668681168410292998207799699749667252,
    22881016557057685032513097846758297735442698120022471238423757374659332787020225402867750117304186,
    16277803105123903545073152917719953433972115227142282619594496340010314209516162059191059186131808,
    7480593987771095092849906193695367047465576016028189556056258672368503006059727986475024625322064,
    809834938576, 88270037021491743579388601965424935545748736538766560299351788833320095906546152734219,
    14192286370952158446507061897439300443132695673846282456954394393826740294927271117417507147972819⟩,
  -- Discriminant -691.
  ⟨88270037021491743579388601965424935545748736538766560299351788833320095906546152734219,
    79403928569223487493980362533730240794580387457014976630537698910875699453936950703932,
    76448559085134068798844282723165342544190937763097782074266335603394233969733883360503,
    66422290099936225145447198587917548051329492222173983653852518261434600862181018638591,
    13084707843012358335396739218853266538971547686092895784892359913587417010868977009073,
    11657300, 7572082473771091383029398056619022890870849617937379035606386636325697559072379,
    74541964447765093833365888807294852577744359935703857459342749467863054949558682054326⟩,
  -- Discriminant -395.
  ⟨7572082473771091383029398056619022890870849617937379035606386636325697559072379,
    1854206666391316600679554168813680620654376597473569085700743784438391331668550,
    6284192760108271989139301483621802341016817476940632080871420280509392593827286,
    4746525297304820817516184616363649266446817110406164973596240058492140444652533,
    3434289796006904419824856158574753626258183138995627940177029081212844050384884,
    6819904105623, 1110291634090268443003446133738250847377076331201894600314727835687,
    5851469590234966334609088119933084858802805634833010835467971238151644335675321⟩,
  -- Discriminant -28.
  ⟨1110291634090268443003446133738250847377076331201894600314727835687,
    821684264382339640595665693399209410522050251001745083714526507606,
    148267068397172434977511332608112724526989397201396211647390075417,
    1059175758173279837955073962004226318583793438780441515783500312298,
    432537307203959378980510134370327068841507876297178012246388640126,
    436691728, 2542506676678493078768476543568165437580490236732719284763,
    1048807555827041850468786582577806276189795206166252185842023598549⟩,
  -- Discriminant -1651.
  ⟨2542506676678493078768476543568165437580490236732719284763,
    492681294843130922819884194379944675079024425987458444072,
    1504410618683672256682671107029314712632195980227517687017,
    1966218456427421082777532324938539246410967259515236535423,
    181308759297962891428295564923613522577487196469606192361,
    752285275660, 3379710807775526306342536322116996890303030449,
    1083369653152539481671371794970683534432672215181268869912⟩,
  -- Discriminant -259.
  ⟨3379710807775526306342536322116996890303030449,
    1374814452535031431203767770001510072435635731,
    916542968356687620802511846667673381623757154,
    3069613699033568885078828696653508157188142464,
    306886998688278400543684404414444849496218586,
    7081415, 477264898014807253400976350831977614679,
    1862609026991164885888948077825985221176507005⟩,
  -- Discriminant -939.
  ⟨477264898014807253400976350831977614679,
    302617933429651330627937596751106508937,
    127970968844495407854898842670235403195,
    408781008712591449207127255459353816512,
    5106510952492166539330266221863683025,
    578939085227340, 824378436683702326926517,
    121520066870237551501464839468707402506⟩,
  -- Discriminant -276.
  ⟨824378436683702326926517,
    241698876182411475776486,
    710718208577409201802002,
    369973009526299964668063,
    216463431348635424531677,
    395508241030, 2084352109921,
    151579739342043329390349⟩,
  -- Discriminant -883.
  ⟨2084352109921,
    398811567563,
    1655442451656,
    161134747168,
    251483570286,
    635671, 3278981,
    1146862041044⟩]

private def basePrime : Nat := 3278981

set_option maxRecDepth 8192 in
private theorem base_check :
    ((List.range 1811).drop 2).all (fun k => basePrime % k != 0) = true := by decide +kernel

private theorem base_prime : Prime basePrime := by
  apply prime_of_large_factors (by decide +kernel)
  intro p hp hd
  by_cases h : 1811 ≤ p
  · have hs : 1811 * 1811 ≤ p * p := Nat.mul_le_mul h h
    exact Nat.lt_of_lt_of_le (by decide +kernel) hs
  · exfalso
    have hmem : p ∈ (List.range 1811).drop 2 := by
      obtain ⟨d, he⟩ : ∃ d, p = 2 + d := ⟨p - 2, by have := hp.1; omega⟩
      rw [he]
      apply List.mem_iff_getElem.mpr
      have hi : d < ((List.range 1811).drop 2).length := by
        simp only [List.length_drop, List.length_range]
        omega
      exact ⟨d, hi, by simp [Nat.add_comm]⟩
    have hc := List.all_eq_true.mp base_check p hmem
    simp [Nat.mod_eq_zero_of_dvd hd] at hc

private def checkChain (n stop : Nat) : List Step → Bool
  | [] => n == stop
  | c :: cs => n == c.n && c.check && checkChain c.r stop cs

private theorem checkChain_sound {n stop : Nat} {cs : List Step}
    (h : checkChain n stop cs = true) (hp : Prime stop) : Prime n := by
  induction cs generalizing n with
  | nil =>
    have he : n = stop := by simpa [checkChain] using h
    exact he ▸ hp
  | cons c cs ih =>
    simp only [checkChain, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hc⟩, ht⟩ := h
    exact Step.sound hc (ih ht)

/-! Four consecutive segments keep each kernel reduction bounded. The endpoints
are the adjoining certificate moduli, so the segment proofs compose directly. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_head :
    checkChain q certificate[3].n (certificate.take 3) = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_upper :
    checkChain certificate[3].n certificate[6].n ((certificate.drop 3).take 3) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_lower :
    checkChain certificate[6].n certificate[10].n ((certificate.drop 6).take 4) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_tail :
    checkChain certificate[10].n basePrime (certificate.drop 10) = true := by decide +kernel

private theorem certified : Prime q :=
  checkChain_sound certificate_head (checkChain_sound certificate_upper
    (checkChain_sound certificate_lower (checkChain_sound certificate_tail base_prime)))

/-- The Curve448, Ed448 and Decaf448 subgroup order has no proper divisor above one. -/
theorem q_prime (k : Nat) (hk : 1 < k) (hlt : k < Curve448Math.q) : ¬ k ∣ Curve448Math.q :=
  certified.2 k hk hlt

end Curve448Math.PrimeQ
