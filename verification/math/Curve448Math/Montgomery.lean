import Curve448Math.PrimeP
import Lean.Elab.Tactic

namespace Curve448Math.Montgomery

open PrimeP Lean.Grind

def A : F := 156326

def OnMontgomery (u v : F) : Prop := v^2 = u^3 + A*u^2 + u

theorem A_sq_sub_4_nonsquare (r : F) : r^2 ≠ A^2 - 4 := by
  intro h
  have hr : r ≠ 0 := by
    intro e
    subst r
    exact (by decide : (0 : F)^2 ≠ A^2 - 4) h
  have euler : (A^2 - 4)^((p-1)/2) = -1 := by decide +kernel
  rw [← h, ← pow_times, show 2*((p-1)/2) = p-1 by decide, fermat hr] at euler
  exact (by decide : (1 : F) ≠ -1) euler

theorem quadratic_ne_zero (x : F) : x^2 + A*x + 1 ≠ 0 := by
  intro h
  apply A_sq_sub_4_nonsquare (2*x + A)
  grobner

theorem basepoint_onMontgomery : ∃ v : F, OnMontgomery 5 v := by
  refine ⟨371544797510038715285196305824221199544664961299603788449609300745443239379763362683463709932811995019946110314575531522067902727759077, ?_⟩
  unfold OnMontgomery
  decide +kernel

inductive MPoint where
  | inf
  | affine (u v : F) (onCurve : OnMontgomery u v)

def mU : MPoint → F
  | .inf => 0
  | .affine u _ _ => u

def invF (x : F) : F := x^(p-2)

def mNeg : MPoint → MPoint
  | .inf => .inf
  | .affine x y h => .affine x (-y) (by unfold OnMontgomery at *; grobner)

/-- The slope of the line through two points (the tangent for a repeated root)
satisfies the divided difference of the cubic. -/
private def Chord (x y u s : F) : Prop :=
  s*(2*y + s*(u-x)) = x^2 + x*u + u^2 + A*(x+u) + 1

private def chordPoint (x y u s : F) (h : OnMontgomery x y) (line : Chord x y u s) : MPoint :=
  let c := s^2 - A - x - u
  .affine c (s*(x-c)-y) (by dsimp [c]; unfold OnMontgomery at *; unfold Chord at line; grobner)

private def tangent (x y : F) := (3*x^2 + 2*A*x + 1)*invF (2*y)

private theorem tangent_chord {x y : F} (hy : y ≠ 0) : Chord x y x (tangent x y) := by
  have e := inv_mul (mul_ne (by decide : (2 : F) ≠ 0) hy)
  change 2*y*invF (2*y) = 1 at e
  unfold Chord tangent
  grobner

def mDouble : MPoint → MPoint
  | .inf => .inf
  | .affine x y h =>
    if hy : y = 0 then .inf else chordPoint x y x (tangent x y) h (tangent_chord hy)

private def secant (x y u v : F) := (v-y)*invF (u-x)

private theorem sub_ne {u x : F} (h : u ≠ x) : u-x ≠ 0 := by
  intro e
  apply h
  grobner

private theorem secant_slope {x y u v : F} (hu : u ≠ x) :
    secant x y u v * (u-x) = v-y := by
  have e := inv_mul (sub_ne hu)
  change (u-x)*invF (u-x) = 1 at e
  unfold secant
  grobner

-- Keep polynomial normalization local to the identities cited in each calculation.
open Lean Elab Tactic Meta in
local elab "polys" "[" ids:ident,* "]" : tactic => do
  let keep ← ids.getElems.mapM getFVarId
  liftMetaTactic1 fun g => g.withContext do
    let mut discard := #[]
    for decl in ← getLCtx do
      if !keep.contains decl.fvarId && (← isProp decl.type) then
        discard := discard.push decl.fvarId
    return ← g.tryClearMany discard

private theorem secant_chord {x y u v : F} (hx : OnMontgomery x y) (hv : OnMontgomery u v)
    (hu : u ≠ x) : Chord x y u (secant x y u v) := by
  have hs := secant_slope (y := y) (v := v) hu
  have fac : (u-x)*(secant x y u v*(2*y + secant x y u v*(u-x)) -
      (x^2+x*u+u^2+A*(x+u)+1)) = 0 := by
    unfold OnMontgomery at hx hv
    calc
      _ = (secant x y u v*(u-x))*(2*y + secant x y u v*(u-x)) -
          (u-x)*(x^2+x*u+u^2+A*(x+u)+1) := by polys []; grobner
      _ = _ := by rw [hs]; polys [hx,hv]; grobner
  rcases zero_product fac with e | e
  · exact False.elim (sub_ne hu e)
  · unfold Chord
    grobner

def mAdd : MPoint → MPoint → MPoint
  | .inf, Q => Q
  | P, .inf => P
  | .affine x y h, .affine u v j =>
    if hu : u = x then
      if v = y then mDouble (.affine x y h) else .inf
    else chordPoint x y u (secant x y u v) h (secant_chord h j hu)


/-- A nonzero projective pair representing the u-coordinate, including infinity. -/
private def Chart (X Z : F) : MPoint → Prop
  | .inf => X ≠ 0 ∧ Z = 0
  | .affine u _ _ => Z ≠ 0 ∧ X = u*Z
private theorem cancelF {a b c : F} (hc : c ≠ 0) (h : a*c = b*c) : a = b := by
  have e : (a-b)*c = 0 := by grobner
  rcases zero_product e with e | e
  · grobner
  · contradiction

private theorem zero_y {x : F} (h : OnMontgomery x 0) : x = 0 := by
  unfold OnMontgomery at h
  change 0 = _ at h
  have e : x*(x^2+A*x+1) = 0 := by grobner
  exact (zero_product e).resolve_right (quadratic_ne_zero x)

private theorem tangent_eq {x y : F} (hy : y ≠ 0) :
    tangent x y * (2*y) = 3*x^2+2*A*x+1 := by
  have h := tangent_chord (x := x) hy
  unfold Chord at h
  grobner

private theorem double_u {x y : F} (h : OnMontgomery x y) (hy : y ≠ 0) :
    (tangent x y ^ 2-A-x-x)*(4*y^2) = (x^2-1)^2 := by
  have ht := tangent_eq (x := x) hy
  calc
    _ = (tangent x y*(2*y))^2-(A+x+x)*(4*y^2) := by polys []; grobner
    _ = _ := by rw [ht]; unfold OnMontgomery at h; rw [h]; grobner

-- The two homogeneous equations select the u-coordinate of the difference.
-- The second equation still records the tangent when the abscissas coincide.
private def Diff (d : F) : MPoint → MPoint → Prop
  | .inf, .inf => False
  | .inf, .affine x _ _ | .affine x _ _, .inf => x = d
  | .affine x y _, .affine u v _ =>
    d*(u-x)^2 = (v+y)^2 - (A+x+u)*(u-x)^2 ∧
    d*((v-y)^2 - (A+x+u)*(u-x)^2) = (x*u-1)^2

private theorem diff_symm {d Q R} (h : Diff d Q R) : Diff d R Q := by
  cases Q <;> cases R <;> try exact h
  obtain ⟨h₁, h₂⟩ := h
  constructor <;> grobner

private theorem double_diff {x y : F} (h : OnMontgomery x y) (hy : y ≠ 0) :
    Diff x (mDouble (.affine x y h)) (.affine x y h) := by
  simp only [mDouble, dite_eq_right hy, chordPoint, Diff]
  let t := tangent x y
  let c := t^2-A-x-x
  change x*(x-c)^2 = (y+(t*(x-c)-y))^2-(A+c+x)*(x-c)^2 ∧
    x*((y-(t*(x-c)-y))^2-(A+c+x)*(x-c)^2) = (c*x-1)^2
  have ht : t*(2*y) = 3*x^2+2*A*x+1 := tangent_eq hy
  have hc : c*(4*y^2) = (x^2-1)^2 := double_u h hy
  have hc' : t^2 = c+A+x+x := by dsimp [c]; grobner
  constructor
  · grobner
  · calc
      _ = x*(4*y^2-2*(t*(2*y))*(x-c)+x*(x-c)^2) := by polys [hc']; grobner
      _ = _ := by
        rw [ht]
        unfold OnMontgomery at h
        rw [h]
        dsimp [c] at *
        polys [ht,h,hc]
        grobner

/-- With e = u-x, write 2y = be and t-s = n, where s and t are the
secant and tangent slopes. The third intersection has abscissa x+bn.
These polynomial identities transport both difference equations, including
the case where the *new* pair has coincident abscissas. -/
private theorem transport_polynomial (x s b e n : F) :
    let y := b*e
    let u := x+e
    let c := x+b*n
    let a := s^2-x-u-c
    let t := s+n
    let l := t^2-a-x-x
    let v := 2*s*(x-c)-y
    let w := 2*t*(x-l)-y
    let d := c+2*s*b+b^2
    let coeff := s*(y-2*s*x)+x*u+x*c+u*c
    let const4 := (y-2*s*x)^2-4*x*u*c
    4*d*(c-l)^2 = (v+w)^2-4*(a+l+c)*(c-l)^2 ∧
    d*((v-w)^2-4*(a+l+c)*(c-l)^2) =
        4*(l*c-coeff)^2-4*const4*(a+l+c) := by
  dsimp
  constructor <;> grobner

private theorem transport_chord {x y u v d s t : F}
    (h : OnMontgomery x y) (he : u ≠ x)
    (hs : s*(u-x) = v-y) (line : Chord x y u s)
    (ht : t*(2*y) = 3*x^2+2*A*x+1)
    (hd : d*(u-x)^2 = (v+y)^2-(A+x+u)*(u-x)^2) :
    let c := s^2-A-x-u
    let l := t^2-A-x-x
    let V := s*(x-c)-y
    let W := t*(x-l)-y
    d*(c-l)^2 = (V+W)^2-(A+l+c)*(c-l)^2 ∧
    d*((V-W)^2-(A+l+c)*(c-l)^2) = (l*c-1)^2 := by
  let e := u-x
  let b := (2*y)*invF e
  let n := t-s
  let c := s^2-A-x-u
  have en : e ≠ 0 := sub_ne he
  have be : b*e = 2*y := by
    have ei : e*invF e = 1 := inv_mul en
    dsimp [b]
    polys [ei]
    grobner
  have ue : x+e = u := by dsimp [e]; grobner
  have se : s*e = v-y := hs
  have ac : s^2-x-u-c = A := by dsimp [c]; grobner
  have tn : s+n = t := by dsimp [n]; grobner
  have bn : x+b*n = c := by
    apply cancelF en
    calc
      _ = x*e+(b*e)*(t-s) := by dsimp [n]; grobner
      _ = _ := by rw [be]; unfold Chord at line; dsimp [c,e]; polys [ht, line]; grobner
  have de : c+2*s*b+b^2 = d := by
    apply cancelF (sq_ne en)
    calc
      _ = c*e^2+2*(s*e)*(b*e)+(b*e)^2 := by polys []; grobner
      _ = _ := by
        rw [be,se]
        dsimp [c,e]
        polys [hd,hs]
        calc
          _ = (v+y)^2-(A+x+u)*(u-x)^2 := by
            have hsq := congrArg (· ^ 2) hs
            grobner
          _ = _ := hd.symm
  have coef : s*(2*y-2*s*x)+x*u+x*c+u*c = 1 := by
    unfold Chord at line
    dsimp [c]
    polys [line]
    grobner
  have con : (2*y-2*s*x)^2-4*x*u*c = 0 := by
    have id : (2*y-2*s*x)^2-4*x*u*c =
        4*(y^2-x^3-A*x^2-x) - 4*x*(s*(2*y-2*s*x)+x*u+x*c+u*c-1) := by
      dsimp [c]; polys []; grobner
    rw [id,coef]
    unfold OnMontgomery at h
    rw [h]
    grobner
  have H := transport_polynomial x s b e n
  dsimp only at H ⊢
  rw [be, ue, bn, ac, tn, de, coef, con] at H
  obtain ⟨h₁,h₂⟩ := H
  constructor
  · apply cancelF (by decide : (4 : F) ≠ 0)
    dsimp [c] at h₁
    polys [h₁]
    grobner
  · apply cancelF (by decide : (4 : F) ≠ 0)
    dsimp [c] at h₂
    polys [h₂]
    grobner

private theorem same_x {d x y v : F} {h j}
    (rel : Diff d (.affine x y h) (.affine x v j)) :
    v = -y ∧ y ≠ 0 ∧ v ≠ y ∧ d*(4*y^2) = (x^2-1)^2 := by
  obtain ⟨h₁,h₂⟩ := rel
  have es : (v+y)^2 = 0 := by polys [h₁]; grobner
  have ev : v+y = 0 := Classical.byContradiction fun hn => sq_ne hn es
  have vn : v = -y := by grobner
  have ed : d*(4*y^2) = (x^2-1)^2 := by polys [h₂, vn]; grobner
  have hy : y ≠ 0 := by
    intro e
    subst y
    have ex := zero_y h
    subst x
    change d*0 = 1 at ed
    rw [Semiring.mul_zero] at ed
    exact (by decide : (0 : F) ≠ 1) ed
  refine ⟨vn,hy,?_,ed⟩
  intro eq
  apply mul_ne (by decide : (2 : F) ≠ 0) hy
  grobner

private theorem diff_step {d Q R} (rel : Diff d Q R) :
    Diff d (mDouble Q) (mAdd Q R) := by
  cases Q with
  | inf => exact rel
  | affine x y h =>
    cases R with
    | inf =>
      change x = d at rel
      subst d
      by_cases hy : y = 0
      · subst y
        simp [mDouble,mAdd,Diff]
      · exact double_diff h hy
    | affine u v j =>
      by_cases he : u = x
      · subst u
        obtain ⟨_,hy,hv,ed⟩ := same_x rel
        simp [mDouble,mAdd,hv,hy,chordPoint,Diff]
        exact cancelF (mul_ne (by decide) (sq_ne hy)) ((double_u h hy).trans ed.symm)
      · have hs := secant_slope (y := y) (v := v) he
        have line := secant_chord h j he
        obtain ⟨hd,_⟩ := rel
        by_cases hy : y = 0
        · subst y
          have ex := zero_y h
          subst x
          simp [mDouble,mAdd,he,chordPoint,Diff]
          apply cancelF (sq_ne he)
          have e := congrArg (· ^ 2) hs
          polys [hd,e]
          grobner
        · simpa only [mDouble,mAdd,dite_eq_right he,dite_eq_right hy,chordPoint,Diff] using
            transport_chord h he hs line (tangent_eq hy) hd

private theorem mAdd_comm (Q R : MPoint) : mAdd Q R = mAdd R Q := by
  cases Q <;> cases R <;> try rfl
  rename_i x y h u v j
  by_cases he : u = x
  · subst u
    by_cases hv : v = y
    · subst v; rfl
    · simp [mAdd,hv,Ne.symm hv]
  · have hs := secant_slope (y := y) (v := v) he
    have ht := secant_slope (y := v) (v := y) (Ne.symm he)
    have eq : secant u v x y = secant x y u v := by
      apply cancelF (sub_ne he)
      polys [hs,ht]
      grobner
    simp only [mAdd,dite_eq_right he,dite_eq_right (Ne.symm he),chordPoint,MPoint.affine.injEq]
    rw [eq]
    constructor <;> grobner

/-- Binary scalar multiplication in the affine chord-and-tangent law.
The odd case adds the two adjacent half multiples. -/
def mMul (k : Nat) (P : MPoint) : MPoint :=
  if k = 0 then .inf else if k = 1 then P else
    if k%2 = 0 then mDouble (mMul (k/2) P)
    else mAdd (mMul (k/2) P) (mMul (k/2+1) P)
termination_by k
decreasing_by all_goals omega

private theorem mul_even (m : Nat) (P : MPoint) :
    mMul (2*m) P = mDouble (mMul m P) := by
  cases m with
  | zero => rw [mMul]; rfl
  | succ m =>
    rw [mMul]
    simp [show 2*(m+1) ≠ 1 by omega, Nat.mul_ne_zero]

private theorem mul_odd (m : Nat) (P : MPoint) :
    mMul (2*m+1) P = mAdd (mMul m P) (mMul (m+1) P) := by
  cases m with
  | zero => simp [mMul, mAdd]
  | succ m =>
    rw [mMul]
    simp [show (2*(m+1)+1)/2 = m+1 by omega]

private theorem multiples_diff {P : MPoint} (hp : P ≠ .inf) (m : Nat) :
    Diff (mU P) (mMul m P) (mMul (m+1) P) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm : m = 0
    · subst m
      rw [show mMul 0 P = .inf by rw [mMul]; rfl, show mMul (0+1) P = P by rw [mMul]; rfl]
      cases P <;> first | contradiction | rfl
    · let n := m/2
      have prev := ih n (by dsimp [n]; omega)
      by_cases even : m%2 = 0
      · have e : m = 2*n := by dsimp [n]; omega
        rw [e,mul_even,mul_odd]
        exact diff_step prev
      · have e : m = 2*n+1 := by dsimp [n]; omega
        rw [e, show 2*n+1+1 = 2*(n+1) by omega, mul_odd,mul_even,mAdd_comm]
        exact diff_symm (diff_step (diff_symm prev))

private def num : MPoint → F
  | .inf => 1
  | .affine u _ _ => u

private def den : MPoint → F
  | .inf => 0
  | .affine .. => 1

private theorem chart_scale {x z c : F} {P : MPoint} (hc : c ≠ 0) (h : Chart x z P) :
    Chart (c*x) (c*z) P := by
  cases P <;> obtain ⟨hn,he⟩ := h <;> exact ⟨mul_ne hc hn,by grobner⟩

private theorem chart_factor {x z : F} {P : MPoint} (h : Chart x z P) :
    ∃ c : F, c ≠ 0 ∧ x = c*num P ∧ z = c*den P := by
  cases P <;> obtain ⟨hn,he⟩ := h
  · exact ⟨x,hn,by change x = x*1; grobner,by change z = x*0; grobner⟩
  · exact ⟨z,hn,by dsimp [num]; grobner,by change z = z*1; grobner⟩

def dblX (x z : F) := (x^2-z^2)^2
def dblZ (x z : F) := 4*x*z*(x^2+A*x*z+z^2)
def sumX (x z u w : F) := 4*(x*u-z*w)^2
def sumZ (d x z u w : F) := 4*d*(x*w-z*u)^2

private theorem chart_double (P : MPoint) :
    Chart (dblX (num P) (den P)) (dblZ (num P) (den P)) (mDouble P) := by
  cases P with
  | inf => exact ⟨by decide,rfl⟩
  | affine x y h =>
    have ez : dblZ x 1 = 4*y^2 := by unfold dblZ OnMontgomery at *; grobner
    by_cases hy : y = 0
    · subst y
      have e := zero_y h
      subst x
      exact ⟨by change dblX 0 1 ≠ 0; decide,rfl⟩
    · simp only [mDouble,dite_eq_right hy,chordPoint,Chart,num,den,ez]
      exact ⟨mul_ne (by decide) (sq_ne hy),by have eq := double_u h hy; unfold dblX; polys [eq]; grobner⟩

private theorem chart_sum {d : F} (hd : d ≠ 0) (Q R : MPoint) (rel : Diff d Q R) :
    Chart (sumX (num Q) (den Q) (num R) (den R))
      (sumZ d (num Q) (den Q) (num R) (den R)) (mAdd Q R) := by
  cases Q <;> cases R
  · exact False.elim rel
  · rename_i u v h
    change u = d at rel
    subst u
    refine ⟨?_,by dsimp [sumX,sumZ,num,den]; grobner⟩
    change 4*d*(1*1-0*d)^2 ≠ 0
    rw [Semiring.zero_mul]
    change 4*d*1 ≠ 0
    rw [Semiring.mul_one]
    exact mul_ne (by decide) hd
  · rename_i x y h
    change x = d at rel
    subst x
    refine ⟨?_,by dsimp [sumX,sumZ,num,den]; grobner⟩
    change 4*d*(d*0-1*1)^2 ≠ 0
    exact mul_ne (mul_ne (by decide) hd) (sq_ne (by rw [Semiring.mul_zero]; decide))
  · rename_i x y h u v j
    by_cases he : u = x
    · subst u
      obtain ⟨_,hy,hv,ed⟩ := same_x rel
      have nz : (x*x-1)^2 ≠ 0 := by
        rw [← Semiring.pow_two, ← ed]
        exact mul_ne hd (mul_ne (by decide) (sq_ne hy))
      simp only [mAdd,ite_eq_right hv,Chart,num,den,sumX,sumZ]
      exact ⟨by rw [Semiring.one_mul]; exact mul_ne (by decide) nz,by grobner⟩
    · obtain ⟨_,ed⟩ := rel
      have hs := secant_slope (y := y) (v := v) he
      simp only [mAdd,dite_eq_right he,chordPoint,Chart,num,den,sumX,sumZ]
      refine ⟨?_,?_⟩
      · rw [Semiring.mul_one,Semiring.one_mul]
        exact mul_ne (mul_ne (by decide) hd) (sq_ne (sub_ne (Ne.symm he)))
      · have eq : (secant x y u v)^2*(u-x)^2 = (v-y)^2 := by
          calc
            _ = (secant x y u v*(u-x))^2 := by polys []; grobner
            _ = _ := congrArg (· ^ 2) hs
        calc
          _ = 4*(d*((v-y)^2-(A+x+u)*(u-x)^2)) := by polys [ed]; grobner
          _ = _ := by rw [← eq]; polys []; grobner


/-- Clear bits 0 and 1, retain bits 2 through 446, and set bit 447. -/
def clamp448 (k : Nat) : Nat := 2^447 + 4*((k % 2^447)/4)

set_option exponentiation.threshold 512 in
theorem clamp_spec (k : Nat) :
    clamp448 k % 4 = 0 ∧ 2^447 ≤ clamp448 k ∧ clamp448 k < 2^448 := by
  have h := Nat.mod_lt k (by decide : 0 < 2^447)
  unfold clamp448
  simp only [Nat.reducePow] at *
  omega

/-- The doubling and differential-addition step from RFC 7748 §5. -/
def ladderStep (x1 x2 z2 x3 z3 : F) : F × F × F × F :=
  let a := x2 + z2
  let aa := a^2
  let b := x2 - z2
  let bb := b^2
  let e := aa - bb
  let da := (x3 - z3)*a
  let cb := (x3 + z3)*b
  (aa*bb, e*(aa+39081*e), (da+cb)^2, x1*(da-cb)^2)

structure LadderState where
  x2 : F
  z2 : F
  x3 : F
  z3 : F
  swap : Bool

def LadderState.cswap (s : LadderState) (swap : Bool) : LadderState :=
  if swap then ⟨s.x3, s.z3, s.x2, s.z2, s.swap⟩ else s

def ladderRound (x1 : F) (s : LadderState) (bit : Bool) : LadderState :=
  let a := s.cswap (s.swap != bit)
  let (x, z, u, w) := ladderStep x1 a.x2 a.z2 a.x3 a.z3
  ⟨x, z, u, w, bit⟩

def ladderRounds (k : Nat) (x1 : F) : Nat → LadderState → LadderState
  | 0, s => s
  | t+1, s => ladderRounds k x1 t (ladderRound x1 s (k.testBit t))

def finishLadder (s : LadderState) : F :=
  let a := s.cswap s.swap
  a.x2 * invF a.z2

/-- X448 on little-endian input integers, returning the canonical output integer. -/
def x448 (k u : Nat) : Nat :=
  let x := residue u
  (finishLadder (ladderRounds (clamp448 k) x 448 ⟨1, 0, x, 1, false⟩)).val

def x448Bytes (k u : Vector UInt8 56) : Vector UInt8 56 :=
  toLEBytes 56 (x448 (leBytes k) (leBytes u))

theorem step_values (x1 x z u w : F) :
    let r := ladderStep x1 x z u w
    r.1 = dblX x z ∧ r.2.1 = dblZ x z ∧
    r.2.2.1 = sumX x z u w ∧ r.2.2.2 = sumZ x1 x z u w := by
  simp only [ladderStep, dblX, dblZ, sumX, sumZ, A]
  exact ⟨by grobner, by grobner, by grobner, by grobner⟩

private theorem chart_rewrite {P x z u w} (h : Chart x z P) (hx : x = u) (hz : z = w) :
    Chart u w P := hx ▸ hz ▸ h


private theorem step_rep {x1 x z u w : F} {Q R : MPoint}
    (hd : x1 ≠ 0) (rel : Diff x1 Q R) (hq : Chart x z Q) (hr : Chart u w R) :
    let r := ladderStep x1 x z u w
    Chart r.1 r.2.1 (mDouble Q) ∧ Chart r.2.2.1 r.2.2.2 (mAdd Q R) := by
  obtain ⟨e₁,e₂,e₃,e₄⟩ := step_values x1 x z u w
  obtain ⟨a,ha,ex,ez⟩ := chart_factor hq
  obtain ⟨b,hb,eu,ew⟩ := chart_factor hr
  constructor
  · rw [e₁,e₂,ex,ez]
    apply chart_rewrite (chart_scale (sq_ne (sq_ne ha)) (chart_double Q)) <;>
      dsimp only [dblX,dblZ] <;> polys [] <;> grobner
  · rw [e₃,e₄,ex,ez,eu,ew]
    apply chart_rewrite (chart_scale (sq_ne (mul_ne ha hb)) (chart_sum hd Q R rel)) <;>
      dsimp only [sumX,sumZ] <;> polys [] <;> grobner
/-- Undoing the pending swap exposes the prefix multiple and its successor. -/
def LadderInvariant (s : LadderState) (P : MPoint) (m : Nat) : Prop :=
  let a := s.cswap s.swap
  Chart a.x2 a.z2 (mMul m P) ∧ Chart a.x3 a.z3 (mMul (m+1) P)

attribute [local irreducible] ladderStep

private theorem ladderRound_spec {x1 s P m} (hp : mU P = x1)
    (hd : x1 ≠ 0) (h : LadderInvariant s P m) (b : Bool) :
    LadderInvariant (ladderRound x1 s b) P (2*m+b.toNat) := by
  have hP : P ≠ .inf := by intro e; subst P; exact hd hp.symm
  have rel := multiples_diff hP m
  rw [hp] at rel
  obtain ⟨lo,hi⟩ := h
  cases b with
  | false =>
    have next := step_rep hd rel lo hi
    simp only [Bool.toNat_false,Nat.add_zero,LadderInvariant,mul_even,mul_odd]
    cases s with | mk x z u w sw => cases sw <;> exact next
  | true =>
    obtain ⟨dbl,sum⟩ := step_rep hd (diff_symm rel) hi lo
    rw [mAdd_comm] at sum
    simp only [Bool.toNat_true,LadderInvariant,show 2*m+1+1 = 2*(m+1) by omega,mul_even,mul_odd]
    cases s with | mk x z u w sw => cases sw <;> exact ⟨sum,dbl⟩

private theorem append_bit (m n t : Nat) :
    m*2^(t+1) + n % 2^(t+1) = (2*m+(n.testBit t).toNat)*2^t + n%2^t := by
  rw [Nat.mod_pow_succ,Nat.pow_succ,Nat.toNat_testBit]
  grind only

/-- The remaining rounds append the low t bits of the decoded scalar to m. -/

theorem ladderRounds_invariant (k : Nat) {x1 P} (hp : mU P = x1) (hd : x1 ≠ 0)
    (t : Nat) (s : LadderState) (m : Nat) (h : LadderInvariant s P m) :
    LadderInvariant (ladderRounds k x1 t s) P (m*2^t + k % 2^t) := by
  induction t generalizing m s with
  | zero =>
    rw [Nat.pow_zero, Nat.mul_one, Nat.mod_one, Nat.add_zero]
    exact h
  | succ t ih =>
    rw [ladderRounds, append_bit]
    exact ih _ _ (ladderRound_spec hp hd h _)

private theorem output_rep {X Z P} (h : Chart X Z P) : X*invF Z = mU P := by
  cases P with
  | inf => rw [h.2, invF, inv_zero, Semiring.mul_zero]; rfl
  | affine x y j =>
    change _ = x
    rw [h.2, Semiring.mul_assoc, show Z * invF Z = 1 from inv_mul h.1, Semiring.mul_one]

private def ZeroState (s : LadderState) := s.x2*s.z2 = 0 ∧ s.x3*s.z3 = 0

private theorem zero_swap {s : LadderState} (h : ZeroState s) (b : Bool) :
    ZeroState (s.cswap b) := by
  cases b
  · exact h
  · exact ⟨h.2,h.1⟩

private theorem zero_round {s} (h : ZeroState s) (b : Bool) :
    ZeroState (ladderRound 0 s b) := by
  let a := s.cswap (s.swap != b)
  have e : a.x2*a.z2 = 0 := (zero_swap h (s.swap != b)).1
  obtain ⟨_, ez, _, ew⟩ := step_values 0 a.x2 a.z2 a.x3 a.z3
  unfold dblZ at ez
  rw [Semiring.mul_assoc 4, e, Semiring.mul_zero, Semiring.zero_mul] at ez
  unfold sumZ at ew
  rw [Semiring.mul_zero, Semiring.zero_mul] at ew
  constructor
  · change (ladderStep 0 a.x2 a.z2 a.x3 a.z3).1 * (ladderStep 0 a.x2 a.z2 a.x3 a.z3).2.1 = 0
    rw [ez, Semiring.mul_zero]
  · change (ladderStep 0 a.x2 a.z2 a.x3 a.z3).2.2.1 * (ladderStep 0 a.x2 a.z2 a.x3 a.z3).2.2.2 = 0
    rw [ew, Semiring.mul_zero]

private theorem zero_rounds (k t : Nat) {s : LadderState} (h : ZeroState s) :
    ZeroState (ladderRounds k 0 t s) := by
  induction t generalizing s with
  | zero => exact h
  | succ t ih => exact ih (zero_round h _)

theorem x448_zero_u (k u : Nat) (h : residue u = 0) : x448 k u = 0 := by
  unfold x448
  rw [h]
  let s := ladderRounds (clamp448 k) 0 448 ⟨1, 0, 0, 1, false⟩
  let a := s.cswap s.swap
  have hz : ZeroState s := zero_rounds _ _ (by unfold ZeroState; decide)
  have prod : a.x2*a.z2 = 0 := (zero_swap hz s.swap).1
  change (a.x2 * invF a.z2).val = 0
  rcases zero_product prod with e | e
  · rw [e, Semiring.zero_mul]; rfl
  · rw [e, invF, inv_zero, Semiring.mul_zero]; rfl

/-- The unique affine point with zero ordinate. -/
def origin : MPoint := .affine 0 0 (by unfold OnMontgomery; decide)

private theorem origin_multiples (n : Nat) : mMul n origin = .inf ∨ mMul n origin = origin := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [mMul]
    split
    · exact Or.inl rfl
    split
    · exact Or.inr rfl
    have lo := ih (n/2) (by omega)
    split
    · rcases lo with e | e <;> rw [e] <;> exact Or.inl rfl
    · have hi := ih (n/2+1) (by omega)
      rcases lo with e | e <;> rcases hi with f | f <;> rw [e,f] <;>
        first | exact Or.inl rfl | exact Or.inr rfl

theorem mMul_four_origin (m : Nat) : mMul (4*m) origin = .inf := by
  rw [show 4*m = 2*(2*m) by omega,mul_even]
  rcases origin_multiples (2*m) with e | e <;> rw [e] <;> rfl

theorem affine_zero_ordinate {x : F} (h : OnMontgomery x 0) :
    MPoint.affine x 0 h = origin := by
  cases zero_y h
  rfl

private theorem point_zero_u {P : MPoint} (hP : P ≠ .inf) (hu : mU P = 0) :
    P = origin := by
  cases P with
  | inf => exact False.elim (hP rfl)
  | affine x y h =>
    change x = 0 at hu
    subst x
    have ey : y^2 = 0 := h.trans (by decide)
    have hz : y = 0 := Classical.byContradiction fun hn => sq_ne hn ey
    subst y
    rfl


private theorem initial_rep {P : MPoint} {x : F} (hP : P ≠ .inf) (hu : mU P = x) :
    LadderInvariant ⟨1, 0, x, 1, false⟩ P 0 := by
  change Chart 1 0 (mMul 0 P) ∧ Chart x 1 (mMul 1 P)
  rw [show mMul 0 P = .inf by rw [mMul]; rfl, show mMul 1 P = P by rw [mMul]; rfl]
  refine ⟨⟨by decide, rfl⟩, ?_⟩
  cases P with
  | inf => exact False.elim (hP rfl)
  | affine u v h =>
    exact ⟨by decide, by change x = u*1; rw [Semiring.mul_one]; exact hu.symm⟩

private theorem mul_inf (k : Nat) : mMul k .inf = .inf := by
  induction k using Nat.strongRecOn with
  | ind n ih =>
    rw [mMul]
    split
    · rfl
    split
    · rfl
    have lo := ih (n/2) (by omega)
    split
    · rw [lo]; rfl
    · rw [lo, ih (n/2+1) (by omega)]; rfl

attribute [local irreducible] ladderRounds

set_option exponentiation.threshold 512 in
/-- The 448-round ladder gives the u-coordinate of the clamped scalar multiple
of any main-curve lift of the input. -/
theorem x448_spec (k u : Nat) (P : MPoint) (hp : mU P = residue u) :
    x448 k u = (mU (mMul (clamp448 k) P)).val := by
  by_cases hd : residue u = 0
  · rw [x448_zero_u k u hd]
    by_cases hP : P = .inf
    · rw [hP, mul_inf]; rfl
    have e := point_zero_u hP (hp.trans hd)
    have four := (clamp_spec k).1
    rw [e, show clamp448 k = 4*(clamp448 k/4) by omega, mMul_four_origin]
    rfl
  · have hP : P ≠ .inf := by rintro rfl; exact hd hp.symm
    have fin := ladderRounds_invariant (clamp448 k) hp hd 448 _ 0 (initial_rep hP hp)
    rw [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (clamp_spec k).2.2] at fin
    exact congrArg Fin.val (output_rep fin.1)

theorem x448Bytes_spec (k u : Vector UInt8 56) (P : MPoint) (hp : mU P = residue (leBytes u)) :
    leBytes (x448Bytes k u) = (mU (mMul (clamp448 (leBytes k)) P)).val := by
  have h := x448_spec (leBytes k) (leBytes u) P hp
  unfold x448Bytes
  rw [leBytes_toLEBytes, h]
  rw [h]
  exact Nat.lt_trans (mU (mMul (clamp448 (leBytes k)) P)).isLt (by decide : p < 256^56)

end Curve448Math.Montgomery
