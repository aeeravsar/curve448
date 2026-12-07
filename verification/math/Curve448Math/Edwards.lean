import Curve448Math.PrimeP
import Curve448Math.PrimeQ
import Lean.Elab.Tactic

namespace Curve448Math.Edwards

open PrimeP Lean.Grind

structure Coords where
  x : Fin p
  y : Fin p
  z : Fin p


def Curve (T : Coords) :=
  T.z^2 * (T.x^2 + T.y^2) = T.z^4 + d * T.x^2 * T.y^2

def OnCurve (P : Coords) : Prop := P.z ≠ 0 ∧ Curve P

def ProjEq (T U : Coords) := T.x*U.z = U.x*T.z ∧ T.y*U.z = U.y*T.z

def identity : Coords := ⟨0, 1, 1⟩

/-- The base point of RFC 8032 §5.2. -/
def basepoint : Coords :=
  ⟨224580040295924300187604334099896036246789641632564134246125461686950415467406032909029192869357953282578032075146446173674602635247710,
   298819210078481492676017930443930673437544040154080242095928241372331506189835876003536878655418784733982303233503462500531545062832660,
   1⟩

theorem identity_onCurve : OnCurve identity := by
  unfold OnCurve Curve
  decide

theorem basepoint_onCurve : OnCurve basepoint := by
  unfold OnCurve Curve
  decide +kernel

def neg (P : Coords) : Coords := ⟨-P.x, P.y, P.z⟩

theorem neg_onCurve {P : Coords} (hp : OnCurve P) : OnCurve (neg P) := by
  refine ⟨hp.1, ?_⟩
  have h := hp.2
  unfold Curve neg at *
  dsimp only
  grobner

def scale (s : Fin p) (T : Coords) : Coords := ⟨s*T.x, s*T.y, s*T.z⟩

theorem scale_curve {T : Coords} (h : Curve T) (s : Fin p) : Curve (scale s T) := by
  unfold Curve scale at *
  dsimp only
  have he := congrArg (s^4 * ·) h
  grobner

theorem cross_scale (s t : Fin p) (T : Coords) : ProjEq (scale s T) (scale t T) := by
  simp only [ProjEq, scale]
  constructor <;> grobner

def affine (x y : Fin p) : Coords := ⟨x, y, 1⟩
def AffineCurve (x y : Fin p) := x^2 + y^2 = 1 + d*x^2*y^2

theorem chart {P : Coords} (h : OnCurve P) :
    ∃ x y, AffineCurve x y ∧ P = scale (P.z) (affine x y) := by
  obtain ⟨hn, he⟩ := h
  let z := P.z
  let iz := z ^ (p-2)
  have hinv : z*iz = 1 := inv_mul hn
  refine ⟨P.x * iz, P.y * iz, ?_, ?_⟩
  · have he' := scale_curve he iz
    change (iz*z)^2 * ((iz*P.x)^2 + (iz*P.y)^2) =
      (iz*z)^4 + d*(iz*P.x)^2*(iz*P.y)^2 at he'
    rw [CommSemiring.mul_comm iz z, hinv] at he'
    unfold AffineCurve
    grobner
  · have recover (a : Fin p) : z*(a*iz) = a := by
      rw [CommSemiring.mul_comm a, ← Semiring.mul_assoc, hinv, Semiring.one_mul]
    change Coords.mk _ _ _ = ⟨z*(P.x*iz), z*(P.y*iz), z*1⟩
    rw [recover, recover, Semiring.mul_one]


theorem affine_onCurve {x y : F} (h : AffineCurve x y) : OnCurve (affine x y) := by
  refine ⟨by change (1 : F) ≠ 0; decide, ?_⟩
  unfold Curve affine
  unfold AffineCurve at h
  grobner

/-- In the affine chart the two denominators are 1 ± dxyuv. -/
def sumCoords (x y u v : Fin p) : Coords :=
  let k := d*x*y*u*v
  ⟨(1-k)*(x*v+y*u), (1+k)*(y*v-x*u), (1-k)*(1+k)⟩

/-- The addition identity factors into two copies of 1 − (dxyuv)²
after substitution of the two input curve equations. -/
private theorem sum_curve {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    Curve (sumCoords x y u v) := by
  let k := d*x*y*u*v
  let s := x*v+y*u
  let t := y*v-x*u
  let f := 1-k
  let g := 1+k
  have factor :
      f^2*s^2 + g^2*t^2 - d*s^2*t^2 =
      ((x^2+y^2)-d*x^2*y^2*(u^2+v^2))*((u^2+v^2)-d*u^2*v^2*(x^2+y^2)) := by
    dsimp [f, g, s, t, k]
    grobner
  have residual : f^2*s^2 + g^2*t^2 - d*s^2*t^2 = (f*g)^2 := by
    rw [factor, hp, hq]
    dsimp [f, g, k]
    grobner
  change (f*g)^2 * ((f*s)^2+(g*t)^2) = (f*g)^4 + d*(f*s)^2*(g*t)^2
  have eq := congrArg ((f*g)^2 * ·) residual
  grobner

theorem no_scaled_square (y u : Fin p) : 1 - d*y^2*u^2 ≠ 0 := by
  intro h
  apply nonsquare (d*y*u)
  have he := congrArg (d * ·) h
  grobner

/-- If either denominator vanished, cu² and cv² would have the same sum
and product as x² and y², with c = dx²y². Consequently one would equal
x², forcing d to be a square. -/
private theorem denominator {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    (d*x*y*u*v)^2 ≠ 1 := by
  intro bad
  unfold AffineCurve at hp hq
  let c := d*x^2*y^2
  have hc : c*(u^2+v^2) = x^2+y^2 := by
    rw [hq, hp]
    dsimp [c]
    grobner
  have hprod : c^2*u^2*v^2 = x^2*y^2 := by
    have he := congrArg (x^2*y^2 * ·) bad
    dsimp [c]
    grobner
  have factor : (x^2 - c*u^2)*(x^2 - c*v^2) = 0 := by
    have he := congrArg (x^2 * ·) hc
    grobner
  have hx : x ≠ 0 := by
    intro hz
    rw [hz, Semiring.mul_zero] at bad
    simp only [Semiring.zero_mul, Semiring.pow_two] at bad
    exact (by decide : (0 : Fin p) ≠ 1) bad
  have rule (w : Fin p) (he : x^2 - c*w^2 = 0) : False := by
    have neq := mul_ne (mul_ne hx hx) (no_scaled_square y w)
    apply neq
    dsimp [c] at he
    grobner
  rcases zero_product factor with hu | hv
  · exact rule _ hu
  · exact rule _ hv

private theorem sum_nonzero {x y u v : Fin p} (hp : AffineCurve x y) (hq : AffineCurve u v) :
    (sumCoords x y u v).z ≠ 0 := by
  have h := denominator hp hq
  change (1 - d*x*y*u*v)*(1 + d*x*y*u*v) ≠ 0
  intro hz
  apply h
  grobner

private theorem sum_self {x y : Fin p} (hp : AffineCurve x y) :
    let e := x^2+y^2
    let j := e-2
    Coords.mk (((x+y)^2-e)*j) (e*(x^2-y^2)) (e*j) = scale (-1) (sumCoords x y x y) := by
  dsimp [sumCoords, scale]
  unfold AffineCurve at hp
  congr 1 <;> grobner

/-- The Edwards addition formulas evaluated on field residues. -/
def add (P Q : Coords) : Coords :=
  let a := Coords.z P * Coords.z Q
  let e := d * Coords.x P * Coords.y P * Coords.x Q * Coords.y Q
  let f := a^2 - e
  let g := a^2 + e
  Coords.mk (a*f*(Coords.x P*Coords.y Q + Coords.y P*Coords.x Q))
    (a*g*(Coords.y P*Coords.y Q - Coords.x P*Coords.x Q)) (f*g)

theorem add_scaled {P Q : Coords} {z w x y u v : F}
    (hP : P = scale z (affine x y)) (hQ : Q = scale w (affine u v)) :
    add P Q = scale ((z*w)^4) (sumCoords x y u v) := by
  rw [hP, hQ]
  simp only [add, scale, affine, sumCoords, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

def double (P : Coords) : Coords :=
  let b := (Coords.x P + Coords.y P)^2
  let c := (Coords.x P)^2
  let d := (Coords.y P)^2
  let e := c + d
  let j := e - (Coords.z P)^2 * 2
  Coords.mk ((b-e)*j) (e*(c-d)) (e*j)


theorem double_scaled {P : Coords} {z x y : F} (h : AffineCurve x y)
    (hP : P = scale z (affine x y)) :
    double P = scale (-(z^4)) (sumCoords x y x y) := by
  rw [hP]
  have hs := congrArg (scale (z^4)) (sum_self h)
  refine Eq.trans ?_ (hs.trans ?_)
  · simp only [double, scale, affine, Coords.mk.injEq]
    exact ⟨by grobner, by grobner, by grobner⟩
  · simp only [scale, Coords.mk.injEq]
    exact ⟨by grobner, by grobner, by grobner⟩

theorem pow4_ne {z : Fin p} (hz : z ≠ 0) : z^4 ≠ 0 := by
  have h := mul_ne (mul_ne hz hz) (mul_ne hz hz)
  intro eq
  apply h
  grobner


theorem add_complete {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    OnCurve (add P Q) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  obtain ⟨u, v, hc', hs'⟩ := chart hq
  rw [add_scaled hs hs']
  exact ⟨mul_ne (pow4_ne (mul_ne hp.1 hq.1)) (sum_nonzero hc hc'), scale_curve (sum_curve hc hc') _⟩

theorem double_complete {P : Coords} (hp : OnCurve P) : OnCurve (double P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs]
  have hn : -(P.z^4) ≠ 0 := by
    intro h
    exact pow4_ne hp.1 (by grobner)
  exact ⟨mul_ne hn (sum_nonzero hc hc), scale_curve (sum_curve hc hc) _⟩

theorem double_eq_add_self {P : Coords} (hp : OnCurve P) : ProjEq (double P) (add P P) := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  rw [double_scaled hc hs, add_scaled hs hs]
  exact cross_scale ..

theorem id_chart : identity = scale 1 (affine 0 1) := rfl

theorem add_identity_left {P : Coords} (hp : OnCurve P) : ProjEq (add identity P) P := by
  obtain ⟨x, y, _, hs⟩ := chart hp
  rw [add_scaled id_chart hs]
  conv => rhs; rw [hs]
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner

theorem add_identity_right {P : Coords} (hp : OnCurve P) : ProjEq (add P identity) P := by
  obtain ⟨x, y, _, hs⟩ := chart hp
  rw [add_scaled hs id_chart]
  conv => rhs; rw [hs]
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner


theorem add_neg_right {P : Coords} (hp : OnCurve P) : ProjEq (add P (neg P)) identity := by
  obtain ⟨x, y, hc, hs⟩ := chart hp
  have hn : neg P = scale P.z (affine (-x) y) := by
    conv => lhs; rw [hs]
    simp only [neg, scale, affine, Coords.mk.injEq]
    exact ⟨by grobner, trivial, by grobner⟩
  rw [add_scaled hs hn, id_chart]
  unfold AffineCurve at hc
  simp only [ProjEq, scale, sumCoords, affine]
  constructor <;> grobner

theorem cross_scale_iff {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) (P Q : Coords) :
    ProjEq (scale s P) (scale t Q) ↔ ProjEq P Q := by
  simp only [ProjEq, scale]
  constructor
  · rintro ⟨hx, hy⟩
    exact ⟨(cancel (mul_ne hs ht)).mp (by grobner), (cancel (mul_ne hs ht)).mp (by grobner)⟩
  · rintro ⟨hx, hy⟩
    constructor <;> grobner

theorem projEq_refl (P : Coords) : ProjEq P P := ⟨rfl, rfl⟩

theorem projEq_symm {P Q : Coords} (h : ProjEq P Q) : ProjEq Q P :=
  ⟨h.1.symm, h.2.symm⟩

theorem projEq_trans {P Q R : Coords} (hq : OnCurve Q)
    (hpq : ProjEq P Q) (hqr : ProjEq Q R) : ProjEq P R := by
  unfold ProjEq at hpq hqr ⊢
  obtain ⟨hx, hy⟩ := hpq
  obtain ⟨jx, jy⟩ := hqr
  have hz : Q.z ≠ 0 := hq.1
  constructor <;> apply (cancel hz).mp <;> grobner

theorem add_projEq_compat {P₁ P₂ Q₁ Q₂ : Coords}
    (hp₁ : OnCurve P₁) (hp₂ : OnCurve P₂) (hq₁ : OnCurve Q₁) (hq₂ : OnCurve Q₂)
    (hP : ProjEq P₁ P₂) (hQ : ProjEq Q₁ Q₂) : ProjEq (add P₁ Q₁) (add P₂ Q₂) := by
  obtain ⟨x, y, _, cP₁⟩ := chart hp₁
  obtain ⟨a, b, _, cP₂⟩ := chart hp₂
  obtain ⟨u, v, _, cQ₁⟩ := chart hq₁
  obtain ⟨m, n, _, cQ₂⟩ := chart hq₂
  rw [cP₁, cP₂, cross_scale_iff (hp₁.1) (hp₂.1)] at hP
  rw [cQ₁, cQ₂, cross_scale_iff (hq₁.1) (hq₂.1)] at hQ
  simp only [ProjEq, affine, Semiring.mul_one] at hP hQ
  rcases hP with ⟨rfl, rfl⟩
  rcases hQ with ⟨rfl, rfl⟩
  rw [add_scaled cP₁ cQ₁, add_scaled cP₂ cQ₂]
  exact cross_scale ..

theorem double_projEq_compat {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : ProjEq (double P) (double Q) :=
  projEq_trans (add_complete hp hp) (double_eq_add_self hp)
    (projEq_trans (add_complete hq hq) (add_projEq_compat hp hq hp hq h h)
      (projEq_symm (double_eq_add_self hq)))

theorem neg_projEq_compat {P Q : Coords} (h : ProjEq P Q) : ProjEq (neg P) (neg Q) := by
  obtain ⟨hx, hy⟩ := h
  simp only [ProjEq, neg]
  exact ⟨by grobner, hy⟩

private theorem add_homogeneous (z w : Fin p) (P Q : Coords) :
    add (scale z P) (scale w Q) = scale ((z*w)^4) (add P Q) := by
  simp only [add, scale, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private def xNumerator (x y u v : Fin p) := x*v + y*u
private def yNumerator (x y u v : Fin p) := y*v - x*u

/-- Projective coordinates for `((x,y) + (u,v)) + (r,s)` after removing
the common factor from the inner sum’s denominator. -/
private def leftSum (x y u v r s : Fin p) : Coords :=
  let A := sumCoords x y u v
  let e := d * xNumerator x y u v * yNumerator x y u v * r * s
  let f := Coords.z A - e
  let g := Coords.z A + e
  Coords.mk (f*(Coords.x A*s + Coords.y A*r)) (g*(Coords.y A*s - Coords.x A*r)) (f*g)

private theorem add_affine_right (x y u v r s : Fin p) :
    add (sumCoords x y u v) (affine r s) =
      scale (Coords.z (sumCoords x y u v)^2) (leftSum x y u v r s) := by
  simp only [add, sumCoords, affine, scale, leftSum, xNumerator, yNumerator,
    Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private theorem add_comm_coords (P Q : Coords) : add P Q = add Q P := by
  simp only [add, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

private theorem affine_assoc (x y u v r s : Fin p)
    (hp : AffineCurve x y) (hq : AffineCurve u v) (hr : AffineCurve r s) :
    ProjEq (leftSum x y u v r s) (leftSum u v r s x y) := by
  let A := sumCoords x y u v
  let B := sumCoords u v r s
  let a := d * xNumerator x y u v * yNumerator x y u v * r * s
  let b := d * xNumerator u v r s * yNumerator u v r s * x * y
  have hx : (Coords.x A*s + Coords.y A*r)*(Coords.z B + b) =
      (Coords.x B*y + Coords.y B*x)*(Coords.z A + a) := by
    simp only [A, B, sumCoords, a, b, xNumerator, yNumerator, d]
    unfold AffineCurve d at hp hq hr
    grobner
  have hy : (Coords.y A*s - Coords.x A*r)*(Coords.z B - b) =
      (Coords.y B*y - Coords.x B*x)*(Coords.z A - a) := by
    clear hx
    simp only [A, B, sumCoords, a, b, xNumerator, yNumerator, d]
    unfold AffineCurve d at hp hq hr
    grobner
  change ProjEq
    (Coords.mk ((Coords.z A-a)*(Coords.x A*s + Coords.y A*r))
      ((Coords.z A+a)*(Coords.y A*s - Coords.x A*r)) ((Coords.z A-a)*(Coords.z A+a)))
    (Coords.mk ((Coords.z B-b)*(Coords.x B*y + Coords.y B*x))
      ((Coords.z B+b)*(Coords.y B*y - Coords.x B*x)) ((Coords.z B-b)*(Coords.z B+b)))
  clear hp hq hr
  simp only [ProjEq]
  constructor <;> grobner

private theorem cross_scaled {P Q : Coords} (h : ProjEq P Q) (z w : Fin p) :
    ProjEq (scale z P) (scale w Q) := by
  simp only [ProjEq, scale] at *
  obtain ⟨hx, hy⟩ := h
  constructor <;> grobner

theorem add_comm {P Q : Coords} : ProjEq (add P Q) (add Q P) := by
  rw [add_comm_coords P Q]
  exact projEq_refl _

theorem add_assoc {P Q R : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (hr : OnCurve R) : ProjEq (add (add P Q) R) (add P (add Q R)) := by
  obtain ⟨x, y, hxy, cP⟩ := chart hp
  obtain ⟨u, v, huv, cQ⟩ := chart hq
  obtain ⟨r, s, hrs, cR⟩ := chart hr
  rw [add_comm_coords P (add Q R), add_scaled cP cQ, add_scaled cQ cR]
  conv in add _ R => rw [cR]
  conv in add _ P => rw [cP]
  rw [add_homogeneous, add_homogeneous, add_affine_right, add_affine_right]
  exact cross_scaled (cross_scaled (affine_assoc x y u v r s hxy huv hrs) _ _) _ _

/-- Repeated addition of a point, starting at the identity. -/
def scalarAction : Nat → Coords → Coords
  | 0, _ => identity
  | n + 1, P => add (scalarAction n P) P

theorem scalarAction_onCurve (n : Nat) {P : Coords} (hp : OnCurve P) :
    OnCurve (scalarAction n P) := by
  induction n with
  | zero => exact identity_onCurve
  | succ n ih => exact add_complete ih hp

theorem scalarAction_add (m n : Nat) {P : Coords} (hp : OnCurve P) :
    ProjEq (scalarAction (m + n) P) (add (scalarAction m P) (scalarAction n P)) := by
  induction n with
  | zero => exact projEq_symm (add_identity_right (scalarAction_onCurve m hp))
  | succ n ih =>
    have hM := scalarAction_onCurve m hp
    have hN := scalarAction_onCurve n hp
    have h := add_projEq_compat (scalarAction_onCurve (m+n) hp) (add_complete hM hN)
      hp hp ih (projEq_refl P)
    exact projEq_trans (add_complete (add_complete hM hN) hp) h (add_assoc hM hN hp)

theorem scalarAction_mul (m n : Nat) {P : Coords} (hp : OnCurve P) :
    ProjEq (scalarAction (m * n) P) (scalarAction m (scalarAction n P)) := by
  induction m with
  | zero => simpa only [Nat.zero_mul, scalarAction] using projEq_refl identity
  | succ m ih =>
    rw [Nat.succ_mul]
    have h₁ := scalarAction_onCurve (m*n) hp
    have h₂ := scalarAction_onCurve n hp
    have h₃ := scalarAction_onCurve m h₂
    exact projEq_trans (add_complete h₁ h₂) (scalarAction_add (m*n) n hp)
      (add_projEq_compat h₁ h₃ h₂ h₂ ih (projEq_refl _))

theorem scalarAction_compat (n : Nat) {P Q : Coords}
    (hp : OnCurve P) (hq : OnCurve Q) (h : ProjEq P Q) :
    ProjEq (scalarAction n P) (scalarAction n Q) := by
  induction n with
  | zero => exact projEq_refl identity
  | succ n ih =>
    exact add_projEq_compat (scalarAction_onCurve n hp) (scalarAction_onCurve n hq) hp hq ih h
theorem scalarAction_identity (n : Nat) : ProjEq (scalarAction n identity) identity := by
  induction n with
  | zero => exact projEq_refl identity
  | succ n ih =>
    have hn := scalarAction_onCurve n identity_onCurve
    exact projEq_trans hn (add_identity_right hn) ih


/-- Evaluate the order certificate by binary doubling and addition. -/
private def binaryMultiple (P : Coords) (n : Nat) : Coords :=
  if n = 0 then identity
  else
    let A := double (binaryMultiple P (n/2))
    if n % 2 = 0 then A else add A P
termination_by n

private theorem binaryMultiple_spec {P : Coords} (hp : OnCurve P) (n : Nat) :
    OnCurve (binaryMultiple P n) ∧ ProjEq (binaryMultiple P n) (scalarAction n P) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [binaryMultiple]
    split
    · rename_i e
      subst n
      exact ⟨identity_onCurve, projEq_refl _⟩
    · obtain ⟨ha, he⟩ := ih (n/2) (by omega)
      let k := n/2
      have hk := scalarAction_onCurve k hp
      have h₂ := double_complete ha
      have he₂ : ProjEq (double (binaryMultiple P k)) (scalarAction (k+k) P) :=
        projEq_trans (double_complete hk) (double_projEq_compat ha hk he)
          (projEq_trans (add_complete hk hk) (double_eq_add_self hk)
            (projEq_symm (scalarAction_add k k hp)))
      split
      · refine ⟨h₂, ?_⟩
        conv in scalarAction n P => rw [show n = k+k by dsimp [k]; omega]
        exact he₂
      · have hn : n = k+k+1 := by dsimp [k]; omega
        refine ⟨add_complete h₂ hp, ?_⟩
        conv in scalarAction n P => rw [hn]
        exact add_projEq_compat h₂ (scalarAction_onCurve (k+k) hp) hp hp he₂ (projEq_refl _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem basepoint_order_certificate : ProjEq (binaryMultiple basepoint q) identity := by
  unfold ProjEq
  decide +kernel

theorem basepoint_period : ProjEq (scalarAction q basepoint) identity := by
  obtain ⟨hp, h⟩ := binaryMultiple_spec basepoint_onCurve q
  exact projEq_trans hp (projEq_symm h) basepoint_order_certificate

theorem scalarAction_reduce {P : Coords} (hp : OnCurve P) {t : Nat}
    (ht : ProjEq (scalarAction t P) identity) (n : Nat) :
    ProjEq (scalarAction (n % t) P) (scalarAction n P) := by
  have ht' := scalarAction_onCurve t hp
  have hmultiple : ProjEq (scalarAction ((n/t)*t) P) identity :=
    projEq_trans (scalarAction_onCurve (n/t) ht') (scalarAction_mul (n/t) t hp)
      (projEq_trans (scalarAction_onCurve (n/t) identity_onCurve)
        (scalarAction_compat (n/t) ht' identity_onCurve ht) (scalarAction_identity (n/t)))
  have hmod := scalarAction_onCurve (n % t) hp
  have hmul := scalarAction_onCurve (n/t*t) hp
  have he : n % t + n/t*t = n := by rw [Nat.mul_comm (n/t), Nat.mod_add_div]
  have h := scalarAction_add (n % t) (n/t*t) hp
  rw [he] at h
  exact projEq_symm (projEq_trans (add_complete hmod hmul) h
    (projEq_trans (add_complete hmod identity_onCurve)
      (add_projEq_compat hmod hmod hmul identity_onCurve (projEq_refl _) hmultiple)
      (add_identity_right hmod)))

theorem basepoint_reduce (n : Nat) :
    ProjEq (scalarAction (n % q) basepoint) (scalarAction n basepoint) :=
  scalarAction_reduce basepoint_onCurve basepoint_period n

/-- A nonidentity point annihilated by the prime q has exact order q. -/
theorem primeOrder {P : Coords} (hp : OnCurve P) (hne : ¬ ProjEq P identity)
    (hperiod : ProjEq (scalarAction q P) identity) (n : Nat) :
    ProjEq (scalarAction n P) identity ↔ q ∣ n := by
  have least {e : Nat} (he : 0 < e ∧ ProjEq (scalarAction e P) identity) :
      ∃ t, (0 < t ∧ ProjEq (scalarAction t P) identity) ∧
        ∀ i, (0 < i ∧ ProjEq (scalarAction i P) identity) → t ≤ i := by
    induction e using Nat.strongRecOn with
    | ind e ih =>
      by_cases h : ∃ i, i < e ∧ (0 < i ∧ ProjEq (scalarAction i P) identity)
      · obtain ⟨i, hi, hi'⟩ := h
        exact ih i hi hi'
      · exact ⟨e, he, fun i hi => Nat.le_of_not_gt (fun hi' => h ⟨i, hi', hi⟩)⟩
  obtain ⟨t, ⟨ht, hT⟩, hmin⟩ := least ⟨q_pos, hperiod⟩
  have dvd {m : Nat} (hm : ProjEq (scalarAction m P) identity) : t ∣ m := by
    apply Nat.dvd_of_mod_eq_zero
    apply Classical.byContradiction
    intro hn
    have h := projEq_trans (scalarAction_onCurve m hp) (scalarAction_reduce hp hT m) hm
    have hle := hmin (m % t) ⟨Nat.pos_of_ne_zero hn, h⟩
    exact (Nat.not_lt_of_ge hle) (Nat.mod_lt m ht)
  have hq := dvd hperiod
  have hl := Nat.le_of_dvd q_pos hq
  have ht1 : t ≠ 1 := by
    rintro rfl
    exact hne (projEq_trans (add_complete identity_onCurve hp)
      (projEq_symm (add_identity_left hp)) hT)
  have eq : t = q := by
    apply Classical.byContradiction
    intro h
    exact PrimeQ.q_prime t (by omega) (by omega) hq
  subst t
  exact ⟨dvd, fun h => by
    have hr := scalarAction_reduce hp hT n
    rw [Nat.mod_eq_zero_of_dvd h] at hr
    exact projEq_symm hr⟩

theorem basepoint_order_q (n : Nat) :
    ProjEq (scalarAction n basepoint) identity ↔ q ∣ n :=
  primeOrder basepoint_onCurve (by unfold ProjEq; decide +kernel) basepoint_period n

/-- The verification equation for a signature scalar (r + k*s) modulo q. -/
theorem ed448_verify_completeness (r k s : Nat) :
    ProjEq (scalarAction ((r+k*s) % q) basepoint)
      (add (scalarAction r basepoint) (scalarAction k (scalarAction s basepoint))) := by
  have hb := basepoint_onCurve
  have hr := scalarAction_onCurve r hb
  have hk := scalarAction_onCurve (k*s) hb
  exact projEq_trans (scalarAction_onCurve (r+k*s) hb) (basepoint_reduce _)
    (projEq_trans (add_complete hr hk) (scalarAction_add r (k*s) hb)
      (add_projEq_compat hr hr hk (scalarAction_onCurve k (scalarAction_onCurve s hb))
        (projEq_refl _) (scalarAction_mul k s hb)))

/-- RFC 8032 §5.2.2. The last byte stores only the sign of the affine x coordinate. -/
def compress (P : Coords) : Vector UInt8 57 :=
  let i := P.z^(p-2)
  (toLEBytes 56 (P.y*i).val).push (if isNeg (P.x*i) then 128 else 0)

private theorem compress_chart {P : Coords} {z x y : F} (hz : z ≠ 0)
    (hc : P = scale z (affine x y)) :
    compress P = (toLEBytes 56 y.val).push (if isNeg x then 128 else 0) := by
  rw [hc]
  unfold compress
  simp only [scale, affine, Semiring.mul_one]
  have h (a : F) : z*a*z^(p-2) = a := by
    rw [CommSemiring.mul_comm z a, Semiring.mul_assoc, inv_mul hz, Semiring.mul_one]
  rw [h, h]

theorem compress_projEq_congr {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : compress P = compress Q := by
  obtain ⟨x,y,_,hc⟩ := chart hp
  obtain ⟨u,v,_,hd⟩ := chart hq
  rw [hc, hd, cross_scale_iff hp.1 hq.1] at h
  simp only [ProjEq, affine, Semiring.mul_one] at h
  obtain ⟨rfl,rfl⟩ := h
  rw [compress_chart hp.1 hc, compress_chart hq.1 hd]

private def recoverX (y : F) := sqrtRatioM1 (y^2-1) (d*y^2-1)

private def withSign (x : F) (sign : Bool) : F := if sign then -x else x

/-- RFC 8032 §5.2.3 with an explicit rejection of the negative encoding of zero. -/
def decompress (bs : Vector UInt8 57) : Option Coords :=
  let n := leBytes bs.pop
  let y := residue n
  let root := recoverX y
  let sign := bs.back == 128
  if n < p ∧ (bs.back = 0 ∨ bs.back = 128) ∧ root.1 = true ∧ (sign = false ∨ root.2 ≠ 0) then
    some (affine (withSign root.2 sign) y)
  else none

private theorem recover_curve {y : F} (h : (recoverX y).1 = true) :
    AffineCurve (recoverX y).2 y := by
  have e := (ratio_ok _ _).mp h
  unfold AffineCurve
  change (d*y^2-1)*(recoverX y).2^2 = y^2-1 at e
  grobner

private theorem recover_accepts {x y : F} (h : AffineCurve x y) : (recoverX y).1 = true := by
  apply ratio_accepts_square (k := x)
  unfold AffineCurve at h
  grobner

private theorem withSign_curve {x y : F} (h : AffineCurve x y) (sign : Bool) :
    AffineCurve (withSign x sign) y := by
  cases sign
  · exact h
  · change AffineCurve (-x) y
    unfold AffineCurve at *
    grobner

private theorem withSign_parity {x : F} (he : isNeg x = false) (sign : Bool)
    (hs : sign = false ∨ x ≠ 0) : isNeg (withSign x sign) = sign := by
  cases sign
  · exact he
  · have hx : x ≠ 0 := hs.resolve_left (by decide)
    have hn := opposite_parity hx
    have h := isNeg_false.mp he
    change ((-x).val % 2 == 1) = true
    exact beq_iff_eq.mpr (by omega)

private theorem unique_x {x u y : F} (hx : AffineCurve x y) (hu : AffineCurve u y)
    (hs : isNeg x = isNeg u) : x = u := by
  have hn := no_scaled_square y 1
  have he : (x^2-u^2)*(1-d*y^2*1^2) = 0 := by
    unfold AffineCurve at *
    grobner
  have eq : x^2 = u^2 := by
    have h := (zero_product he).resolve_right hn
    grobner
  rcases square_eq eq with e | e
  · exact e
  by_cases hz : u = 0
  · rw [e, hz]; decide
  · have hn := opposite_parity hz
    unfold isNeg at hs
    rw [e] at hs
    cases h : u.val % 2 == 1
    · have h₁ := beq_eq_false_iff_ne.mp h
      have h₂ := beq_eq_false_iff_ne.mp (hs.trans h)
      omega
    · have h₁ := beq_iff_eq.mp h
      have h₂ := beq_iff_eq.mp (hs.trans h)
      omega

theorem decompress_onCurve {bs : Vector UInt8 57} {P : Coords}
    (h : decompress bs = some P) : OnCurve P := by
  simp only [decompress] at h
  split at h
  · rename_i valid
    cases h
    exact affine_onCurve (withSign_curve (recover_curve valid.2.2.1) _)
  · contradiction

private theorem p_lt_bytes : p < 256^56 := by decide

private theorem decompress_affine {x y : F} (h : AffineCurve x y) :
    decompress ((toLEBytes 56 y.val).push (if isNeg x then 128 else 0)) = some (affine x y) := by
  let sign := isNeg x
  let tag : UInt8 := if sign then 128 else 0
  have htag : tag = 0 ∨ tag = 128 := by cases hsign : sign <;> simp [tag, hsign]
  have hs : (tag == 128) = sign := by cases hsign : sign <;> simp [tag, hsign]
  have hy : residue y.val = y := Fin.ext (Nat.mod_eq_of_lt y.isLt)
  have hr := recover_accepts h
  have hx := recover_curve hr
  have he : isNeg (recoverX y).2 = false := (sqrtRatioM1_spec _ _).2.2.2.1
  have hn : sign = false ∨ (recoverX y).2 ≠ 0 := by
    by_cases hz : (recoverX y).2 = 0
    · left
      have eq : x = 0 := by
        have ne := no_scaled_square y 1
        have prod : x^2*(1-d*y^2*1^2) = 0 := by
          rw [hz] at hx
          unfold AffineCurve at *
          grobner
        exact Classical.byContradiction (fun hn => sq_ne hn ((zero_product prod).resolve_right ne))
      exact isNeg_false.mpr (by rw [eq]; rfl)
    · exact Or.inr hz
  have hroot := unique_x (withSign_curve hx sign) h (withSign_parity he sign hn)
  unfold decompress
  dsimp only
  rw [Vector.pop_push, Vector.back_eq_getElem, Vector.getElem_push_last, leBytes_toLEBytes (Nat.lt_trans y.isLt p_lt_bytes), hy, hs]
  rw [ite_eq_left ⟨y.isLt, htag, hr, hn⟩, hroot]

theorem decompress_compress_roundtrip {P : Coords} (hp : OnCurve P) :
    ∃ Q, decompress (compress P) = some Q ∧ ProjEq Q P := by
  obtain ⟨x,y,hxy,hc⟩ := chart hp
  refine ⟨affine x y, ?_, ?_⟩
  · rw [compress_chart hp.1 hc]
    exact decompress_affine hxy
  · conv => rhs; rw [hc]
    simpa only [scale, affine, Semiring.one_mul] using cross_scale 1 P.z (affine x y)

theorem compress_decompress {bs : Vector UInt8 57} {P : Coords}
    (h : decompress bs = some P) : compress P = bs := by
  have hs : bs.pop.push bs.back = bs := Vector.push_pop_back bs
  simp only [decompress] at h
  split at h
  · rename_i valid
    cases h
    let y := residue (leBytes bs.pop)
    let x := (recoverX y).2
    let sign := bs.back == 128
    have he : isNeg x = false := (sqrtRatioM1_spec _ _).2.2.2.1
    have ht : (if sign then 128 else (0 : UInt8)) = bs.back := by
      rcases valid.2.1 with e | e
      · simp [sign, e]
      · simp [sign, e]
    rw [compress_chart (z := 1) (x := withSign x sign) (y := y) (by decide)
      (by simp only [scale, affine, Semiring.one_mul] <;> rfl),
      withSign_parity he sign valid.2.2.2, ht]
    change (toLEBytes 56 (leBytes bs.pop % p)).push bs.back = bs
    rw [Nat.mod_eq_of_lt valid.1, toLEBytes_leBytes, hs]
  · contradiction

theorem canonical_iff (bs : Vector UInt8 57) :
    (∃ P, decompress bs = some P) ↔ ∃ P, OnCurve P ∧ compress P = bs := by
  constructor
  · rintro ⟨P,h⟩
    exact ⟨P, decompress_onCurve h, compress_decompress h⟩
  · rintro ⟨P,hp,rfl⟩
    obtain ⟨Q,h,_⟩ := decompress_compress_roundtrip hp
    exact ⟨Q,h⟩

end Curve448Math.Edwards
