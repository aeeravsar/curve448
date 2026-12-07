import Curve448Math.Edwards

namespace Curve448Math.Decaf

open PrimeP Edwards Lean.Grind

attribute [local irreducible] sqrtRatioM1

def sqrtMinusD : F := 98944233647732219769177004876929019128417576295529901074099889598043702116001257856802131563896515373927712232092845883226922417596214

def invSqrtMinusD : F := 315019913931389607337177038330951043522456072897266928557328499619017160722351061360252776265186336876723201881398623946864393857820716

theorem sqrtMinusD_spec : sqrtMinusD ^ 2 = 39081 ∧ sqrtMinusD * invSqrtMinusD = 1 := by
  decide +kernel

def orderTwo : Coords := affine 0 (-1)
def generator : Coords := double basepoint

def DecafEq (P Q : Coords) : Prop := P.x * Q.y = P.y * Q.x

def IsEven (P : Coords) : Prop := ∃ R, OnCurve R ∧ DecafEq P (double R)

private abbrev Chart (P : Coords) (s x y : F) := P = scale s (affine x y)

private theorem det_scale {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) (T U : Coords) :
    DecafEq (scale s T) (scale t U) ↔ DecafEq T U := by
  unfold DecafEq scale
  dsimp only
  rw [← cancel (s := s*t) (mul_ne hs ht) (x := (Coords.x T)*(Coords.y U)) (y := (Coords.y T)*(Coords.x U))]
  constructor <;> intro h <;> grobner

private theorem order_chart : Chart orderTwo 1 0 (-1) := by
  simp only [Chart, orderTwo, scale, affine, Semiring.one_mul]

theorem orderTwo_onCurve : OnCurve orderTwo := affine_onCurve (by unfold AffineCurve; decide)

private theorem torsion_chart {P : Coords} {s x y}
    (hc : Chart P s x y) : Chart (Edwards.add P orderTwo) (s^4) (-x) (-y) := by
  have h := add_scaled hc order_chart
  rw [Semiring.mul_one] at h
  refine h.trans ?_
  simp only [sumCoords, scale, affine, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

/-- With the cross product zero, subtracting the two curve equations gives
`(y²-v²)(1-d x²v²) = 0`. The second factor cannot vanish. Interchanging
the coordinates gives the corresponding statement for X, including Y = 0. -/
private theorem same_y_square {x y u v : F} (hp : AffineCurve x y) (hq : AffineCurve u v)
    (he : x*v = y*u) : y^2 = v^2 := by
  unfold AffineCurve at hp hq
  have crossSq := congrArg (· ^ 2) he
  have h₁ := congrArg (· * v^2) hp
  have h₂ := congrArg (· * y^2) hq
  have factor : (1-d*x^2*v^2)*(y^2-v^2) = 0 := by grobner
  rcases zero_product factor with h | h
  · exact False.elim (no_scaled_square x v h)
  · grobner

private theorem affine_eq_sign {x y u v : F} (hp : AffineCurve x y) (hq : AffineCurve u v)
    (he : x*v = y*u) : (x = u ∧ y = v) ∨ (x = -u ∧ y = -v) := by
  have swap {a b : F} (h : AffineCurve a b) : AffineCurve b a := by
    unfold AffineCurve at *
    grobner
  rcases square_eq (same_y_square (swap hp) (swap hq) he.symm) with hx | hx <;>
    rcases square_eq (same_y_square hp hq he) with hy | hy
  · exact Or.inl ⟨hx, hy⟩
  · have h : u*v = 0 := (cancel (by decide : (2 : F) ≠ 0)).mp (by grobner)
    rcases zero_product h with h | h
    · exact Or.inr ⟨by grobner, hy⟩
    · exact Or.inl ⟨hx, by grobner⟩
  · have h : u*v = 0 := (cancel (by decide : (2 : F) ≠ 0)).mp (by grobner)
    rcases zero_product h with h | h
    · exact Or.inl ⟨by grobner, hy⟩
    · exact Or.inr ⟨hx, by grobner⟩
  · exact Or.inr ⟨hx, hy⟩

theorem decafEq_iff_torsion {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    DecafEq P Q ↔ ProjEq P Q ∨ ProjEq P (Edwards.add Q orderTwo) := by
  obtain ⟨x,y,hxy,hP⟩ := chart hp
  obtain ⟨u,v,huv,hQ⟩ := chart hq
  rw [torsion_chart hQ, hP, hQ]
  have hz : (scale Q.z (affine u v)).z = Q.z := by
    simp only [scale, affine, Semiring.mul_one]
  rw [hz, det_scale hp.1 hq.1, cross_scale_iff hp.1 hq.1, cross_scale_iff hp.1 (pow4_ne hq.1)]
  simp only [DecafEq, ProjEq, affine, Semiring.mul_one]
  constructor
  · exact affine_eq_sign hxy huv
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> grobner

theorem decafEq_refl (P : Coords) : DecafEq P P := by
  unfold DecafEq
  grobner

theorem decafEq_symm {P Q : Coords} (h : DecafEq P Q) : DecafEq Q P := by
  unfold DecafEq at *
  grobner

theorem decafEq_trans {P Q R : Coords} (hp : OnCurve P) (hq : OnCurve Q) (hr : OnCurve R)
    (h₁ : DecafEq P Q) (h₂ : DecafEq Q R) : DecafEq P R := by
  obtain ⟨x,y,hxy,hP⟩ := chart hp
  obtain ⟨u,v,huv,hQ⟩ := chart hq
  obtain ⟨a,b,hab,hR⟩ := chart hr
  rw [hP, hQ, det_scale (hp.1) (hq.1)] at h₁
  rw [hQ, hR, det_scale (hq.1) (hr.1)] at h₂
  rw [hP, hR, det_scale (hp.1) (hr.1)]
  change u*b = v*a at h₂
  change x*b = y*a
  rcases affine_eq_sign hxy huv h₁ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> grobner

theorem decafEq_orderTwo {P : Coords} (hp : OnCurve P) : DecafEq (Edwards.add P orderTwo) P :=
  (decafEq_iff_torsion (add_complete hp orderTwo_onCurve) hp).mpr (Or.inr ⟨rfl,rfl⟩)

theorem decafEq_add_compat {P₁ P₂ Q₁ Q₂ : Coords}
    (hp₁ : OnCurve P₁) (hp₂ : OnCurve P₂) (hq₁ : OnCurve Q₁) (hq₂ : OnCurve Q₂)
    (hP : DecafEq P₁ P₂) (hQ : DecafEq Q₁ Q₂) :
    DecafEq (Edwards.add P₁ Q₁) (Edwards.add P₂ Q₂) := by
  obtain ⟨x,y,hxy,cP₁⟩ := chart hp₁
  obtain ⟨a,b,hab,cP₂⟩ := chart hp₂
  obtain ⟨u,v,huv,cQ₁⟩ := chart hq₁
  obtain ⟨m,n,hmn,cQ₂⟩ := chart hq₂
  rw [cP₁, cP₂, det_scale (hp₁.1) (hp₂.1)] at hP
  rw [cQ₁, cQ₂, det_scale (hq₁.1) (hq₂.1)] at hQ
  rw [add_scaled cP₁ cQ₁, add_scaled cP₂ cQ₂,
    det_scale (pow4_ne (mul_ne (hp₁.1) (hq₁.1))) (pow4_ne (mul_ne (hp₂.1) (hq₂.1)))]
  rcases affine_eq_sign hxy hab hP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases affine_eq_sign huv hmn hQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp only [DecafEq, sumCoords] <;> grobner

private theorem decafEq_of_projEq {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : ProjEq P Q) : DecafEq P Q :=
  (decafEq_iff_torsion hp hq).mpr (Or.inl h)

theorem decafEq_neg_compat {P Q : Coords} (h : DecafEq P Q) : DecafEq (neg P) (neg Q) := by
  simp only [DecafEq, neg] at *
  grobner

theorem decafEq_double_compat {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : DecafEq P Q) : DecafEq (double P) (double Q) :=
  decafEq_trans (double_complete hp) (add_complete hp hp) (double_complete hq)
    (decafEq_of_projEq (double_complete hp) (add_complete hp hp) (double_eq_add_self hp))
    (decafEq_trans (add_complete hp hp) (add_complete hq hq) (double_complete hq)
      (decafEq_add_compat hp hq hp hq h h)
      (decafEq_of_projEq (add_complete hq hq) (double_complete hq)
        (projEq_symm (double_eq_add_self hq))))

theorem decafEq_scalarAction_compat (n : Nat) {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : DecafEq P Q) : DecafEq (scalarAction n P) (scalarAction n Q) := by
  induction n with
  | zero => exact decafEq_refl identity
  | succ n ih =>
    exact decafEq_add_compat (scalarAction_onCurve n hp) (scalarAction_onCurve n hq) hp hq ih h

private abbrev K := sqrtMinusD
private abbrev I := invSqrtMinusD
private theorem k_sq : K^2 = 39081 := sqrtMinusD_spec.1
private theorem ki_mul : K*I = 1 := sqrtMinusD_spec.2
private abbrev C : F := 39082

private theorem neg_one_zero : (0 : F) ≠ 1 := by decide

private def invF (a : F) : F := a^(p-2)

private theorem inverse {a : F} (h : a ≠ 0) : a*invF a = 1 := inv_mul h

private def U (s : F) := 1+s^2
private def V (s : F) := U s ^ 2 + 156324*s^2

private theorem V_alt (s : F) : V s = (1-s^2)^2 + 4*C*s^2 := by
  unfold V U C
  grobner

private def encU (x t : F) := (x+t)*(x-t)
private def encDen (x t : F) := encU x t * x^2 * C
private def encRatio (x t i : F) := abs (i * encU x t * K)
private def encS (x z t i : F) := abs (i*x*(I*encRatio x t i*z-t)*C)

private def decX (s i : F) := abs (2*s*i*U s*K) * i * V s * I
private def decY (s i : F) := (1-s^2)*i*U s

private def encodedField (P : Coords) : F :=
  let x := P.x*P.z
  let z := P.z^2
  let t := P.x*P.y
  encS x z t (sqrtRatioM1 1 (encDen x t)).2

/-- RFC 9496 §5.3.2, using the extended coordinates (XZ, YZ, Z², XY). -/
def encode (P : Coords) : Vector UInt8 56 := toLEBytes 56 (encodedField P).val

private def decodedPoint (s i : F) : Coords := affine (decX s i) (decY s i)

def decode (bs : Vector UInt8 56) : Option Coords :=
  let n := leBytes bs
  let s := residue n
  let root := sqrtRatioM1 1 (V s * U s ^ 2)
  if n < p ∧ isNeg s = false ∧ root.1 = true then some (decodedPoint s root.2) else none

private theorem decoded {b : Vector UInt8 56} {P : Coords} (h : decode b = some P) :
    let s := residue (leBytes b)
    let i := (sqrtRatioM1 1 (V s*U s^2)).2
    leBytes b < p ∧ s.val % 2 = 0 ∧ V s*U s^2*i^2 = 1 ∧ P = decodedPoint s i := by
  simp only [decode] at h
  split at h
  · rename_i ok
    cases h
    exact ⟨ok.1, isNeg_false.mp ok.2.1, (ratio_ok _ _).mp ok.2.2, rfl⟩
  · contradiction

private theorem decode_squares {s i : F} (h : V s*U s^2*i^2 = 1) :
    decX s i ^ 2 * U s ^ 2 = 4*s^2 ∧ decY s i ^ 2 * V s = (1-s^2)^2 := by
  have hi : V s * (i*U s)^2 = 1 := by grobner
  constructor
  · unfold decX
    calc
      _ = abs (2*s*i*U s*K)^2 * i^2 * V s^2 * I^2 * U s^2 := by grobner
      _ = 4*s^2 * (K*I)^2 * (V s * U s^2*i^2)^2 := by rw [abs_sq]; grobner
      _ = _ := by rw [ki_mul,h]; grobner
  · unfold decY
    calc
      _ = (1-s^2)^2 * (V s * (i*U s)^2) := by grobner
      _ = _ := by rw [hi]; grobner

private theorem dec_curve {s i : F} (h : V s*U s^2*i^2 = 1) : AffineCurve (decX s i) (decY s i) := by
  obtain ⟨hx,hy⟩ := decode_squares h
  have hn : U s^2 * V s ≠ 0 := by
    intro e
    have : V s*U s^2*i^2 = 0 := by grobner
    exact neg_one_zero (this.symm.trans h)
  unfold AffineCurve
  apply (cancel hn).mp
  let x := decX s i
  let y := decY s i
  change U s^2 * V s * (x^2+y^2) = U s^2 * V s * (1+d*x^2*y^2)
  change x^2 * U s^2 = _ at hx
  change y^2 * V s = _ at hy
  calc
    _ = V s*(x^2*U s^2) + U s^2*(y^2*V s) := by grobner
    _ = U s^2*V s + d*(4*s^2)*(1-s^2)^2 := by rw [hx,hy]; unfold V U d; grobner
    _ = _ := by rw [← hx,← hy]; grobner

theorem decode_onCurve {b : Vector UInt8 56} {P : Coords} (h : decode b = some P) : OnCurve P := by
  obtain ⟨_, _, hi, rfl⟩ := decoded h
  exact affine_onCurve (dec_curve hi)

private theorem p_lt_bytes : p < 256^56 := by decide

private def RootLaw (a i : F) :=
  (a = 0 → i = 0) ∧ (a ≠ 0 → a*i^2 = 1 ∨ a*i^2 = -1)

private theorem rootLaw (v : F) : RootLaw v (sqrtRatioM1 1 v).2 :=
  ⟨fun hz => by rw [hz, ratio_zero_v], ratio_cases 1 v⟩

private theorem root_unique {a i j : F} (hi : RootLaw a i) (hj : RootLaw a j) : i^2 = j^2 := by
  by_cases ha : a = 0
  · rw [hi.1 ha,hj.1 ha]
  have excl (x y : F) (hx : a*x^2 = 1) (hy : a*y^2 = -1) : False := by
    apply minus_one_nonsquare (a*x*y)
    calc
      _ = (a*x^2)*(a*y^2) := by grobner
      _ = _ := by rw [hx,hy]; grobner
  apply (cancel ha).mp
  rcases hi.2 ha with h | h <;> rcases hj.2 ha with g | g
  · exact h.trans g.symm
  · exact False.elim (excl i j h g)
  · exact False.elim (excl j i g h)
  · exact h.trans g.symm

private theorem root_witness {a j : F} (h : a*j^2 = 1) : RootLaw a j := by
  constructor
  · intro hz; rw [hz,Semiring.zero_mul] at h; contradiction
  · exact fun _ => Or.inl h

private theorem root_scale {a i w : F} (hw : w ≠ 0) (h : RootLaw (a*w^4) i) :
    RootLaw a (i*w^2) := by
  constructor
  · intro hz
    rw [h.1 (by rw [hz,Semiring.zero_mul]),Semiring.zero_mul]
  · intro hn
    rcases h.2 (mul_ne hn (pow4_ne hw)) with e | e
    · left; grobner
    · right; grobner

private theorem enc_scale (x t i w : F) :
    encS (w*x) w (w*t) i = encS x 1 t (i*w^2) := by
  unfold encS encRatio
  have h : i*encU (w*x) (w*t)*K = i*w^2*encU x t*K := by unfold encU; grobner
  rw [h]
  apply congrArg abs
  grobner

private theorem encoding_chart {P : Coords} {z x y : F} (hz : z ≠ 0) (hc : Chart P z x y) :
    ∃ i, RootLaw (encDen x (x*y)) i ∧ encodedField P = encS x 1 (x*y) i := by
  let a := z^2*x
  let b := z^2*(x*y)
  let i := (sqrtRatioM1 1 (encDen a b)).2
  have hd : encDen a b = encDen x (x*y)*(z^2)^4 := by
    unfold encDen encU a b
    grobner
  have hi : RootLaw (encDen a b) i := rootLaw _
  rw [hd] at hi
  refine ⟨i*(z^2)^2, root_scale (sq_ne hz) hi, ?_⟩
  rw [hc]
  simp only [encodedField, scale, affine, Semiring.mul_one]
  rw [show z*x*z = a by unfold a; grobner, show z*x*(z*y) = b by unfold b; grobner]
  exact enc_scale x (x*y) i (z^2)

private theorem enc_congr {x x' t i j : F} (hx : x^2 = x'^2)
    (hi : RootLaw (encDen x t) i) (hj : RootLaw (encDen x' t) j) :
    encS x 1 t i = encS x' 1 t j := by
  have hu : encU x t = encU x' t := by unfold encU; grobner
  have hd : encDen x t = encDen x' t := by unfold encDen; rw [hu,hx]
  have hij := root_unique (hd ▸ hi) hj
  have hr : encRatio x t i = encRatio x' t j := by
    unfold encRatio; apply abs_eq; rw [hu]; grobner
  unfold encS
  rw [hr]
  apply abs_eq
  grobner

theorem encode_decafEq_invariant {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (h : DecafEq P Q) : encode P = encode Q := by
  obtain ⟨x,y,hxy,cP⟩ := chart hp
  obtain ⟨u,v,huv,cQ⟩ := chart hq
  obtain ⟨i,hi,he⟩ := encoding_chart hp.1 cP
  obtain ⟨j,hj,hf⟩ := encoding_chart hq.1 cQ
  rw [cP,cQ,det_scale (hp.1) (hq.1)] at h
  have eq : encodedField P = encodedField Q := by
    rw [he,hf]
    rcases affine_eq_sign hxy huv h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact enc_congr rfl hi hj
    · rw [show -u * -v = u*v by grobner] at hi ⊢
      exact enc_congr (by grobner) hi hj
  exact congrArg (fun a : F => toLEBytes 56 a.val) eq

private theorem V_ne (s : F) : V s ≠ 0 := by
  intro e
  by_cases hz : s = 0
  · subst s; exact (by decide : V 0 ≠ 0) e
  have hi := inverse (mul_ne (by decide : (2:F) ≠ 0) hz)
  apply nonsquare (U s * invF (2*s))
  have h : U s^2 = d*(2*s)^2 := by unfold V at e; unfold d; grobner
  calc
    _ = U s^2 * invF (2*s)^2 := by grobner
    _ = d * ((2*s)*invF (2*s))^2 := by rw [h]; grobner
    _ = _ := by rw [hi]; grobner

private abbrev M : F := 78163
private def mapU (r : F) := (d*(r-1)+1)*(d*(r-1)-r)

private theorem map_identity (r : F) :
    ((r-1)*M)^2-(r+1)^2 = 4*mapU r := by unfold M mapU d; grobner

private theorem map_w {r q sign : F}
    (h : (q=0 ∧ sign = -1) ∨
      (q^2*(r+1)*mapU r = M ∧ sign = 1) ∨ (q^2*(r+1)*mapU r = r*M ∧ sign = -1)) :
    let s := q*(r+1)
    (q*s*(r-1)*M + sign)^2 = V s := by
  dsimp only
  let k := q^2*(r+1)
  have hs : (q*(r+1))^2 = k*(r+1) := by dsimp only [k]; grobner
  have hw : q*(q*(r+1)) = k := by dsimp only [k]; grobner
  have hv : V (q*(r+1)) = (k*(r+1))^2+2*M*k*(r+1)+1 := by
    unfold V U
    rw [hs]
    unfold M; grobner
  rw [hv,hw]
  rcases h with ⟨rfl,rfl⟩ | ⟨he,rfl⟩ | ⟨he,rfl⟩
  · dsimp only [k]; grobner
  all_goals
    change k*mapU r = _ at he
    have h' := congrArg (k^2 * ·) (map_identity r)
    have he' := congrArg (4*k * ·) he
    grobner

private theorem map_curve {s w : F} (hw : w^2 = V s) :
    let a := 2*abs s
    let b := s^2+1
    let c := s^2-1
    (b*w ≠ 0) ∧ Curve (Coords.mk (a*w) (c*b) (b*w)) := by
  dsimp only
  have wn : w ≠ 0 := by intro e; apply V_ne s; rw [← hw,e]; exact (by decide : (0:F)^2 = 0)
  refine ⟨mul_ne (by have := one_plus_sq s; intro e; apply this; grobner) wn, ?_⟩
  have hh : (2*abs s)^2 = 4*s^2 := by
    calc
      _ = 4*(abs s)^2 := by grobner
      _ = _ := by rw [abs_sq]
  have e : (2*abs s)^2*w^2 + (s^2-1)^2*(s^2+1)^2 =
      (s^2+1)^2*w^2 + d*(2*abs s)^2*(s^2-1)^2 := by
    rw [hh,hw]; unfold V U d; grobner
  have := congrArg ((s^2+1)^2 * w^2 * ·) e
  unfold Curve
  dsimp only
  grobner

def map (t : F) : Coords :=
  let r := -t^2
  let root := sqrtRatioM1 M ((r+1)*mapU r)
  let v := if root.1 then root.2 else t*root.2
  let sign : F := if root.1 then 1 else -1
  let s := v*(r+1)
  let w := v*s*(r-1)*M + sign
  ⟨2*abs s*w, (s^2-1)*(s^2+1), (s^2+1)*w⟩

private theorem map_branch (t : F) :
    let r := -t^2
    let den := (r+1)*mapU r
    let root := sqrtRatioM1 M den
    let v := if root.1 then root.2 else t*root.2
    let sign : F := if root.1 then 1 else -1
    (v = 0 ∧ sign = -1) ∨ (v^2*(r+1)*mapU r = M ∧ sign = 1) ∨
      (v^2*(r+1)*mapU r = r*M ∧ sign = -1) := by
  let den := (-t^2+1)*mapU (-t^2)
  change let v := if (sqrtRatioM1 M den).1 then (sqrtRatioM1 M den).2 else t*(sqrtRatioM1 M den).2
         let sign : F := if (sqrtRatioM1 M den).1 then 1 else -1
         (v = 0 ∧ sign = -1) ∨ (v^2*(-t^2+1)*mapU (-t^2) = M ∧ sign = 1) ∨
           (v^2*(-t^2+1)*mapU (-t^2) = (-t^2)*M ∧ sign = -1)
  dsimp only
  cases ok : (sqrtRatioM1 M den).1
  · simp only [Bool.false_eq_true, ite_false, and_true]
    by_cases hz : den = 0
    · left
      rw [hz, ratio_zero_v, Semiring.mul_zero]
    · rcases ratio_cases M den hz with h | h
      · exact Bool.noConfusion (ok.symm.trans ((ratio_ok M den).mpr h))
      · right; right
        dsimp only [den] at h
        grobner
  · simp only [ite_true, and_true]
    right; left
    have h := (ratio_ok M den).mp ok
    dsimp only [den] at h
    grobner

/-- The sign in the decoder is fixed by the nonnegative square root `K*A`.
The product XY distinguishes the two possible signs of the decoded slope. -/
private def decA (s i : F) := I * abs (2*s*i*U s*K)

private theorem decA_spec {s i : F} (hi : V s*U s^2*i^2 = 1) :
    let a := decA s i
    a^2 = (2*s*i*U s)^2 ∧ C*a^2 = 1-decY s i^2 ∧
    a*(1-s^2) = decX s i*decY s i*U s ∧ (K*a).val % 2 = 0 := by
  dsimp only
  have ha : decA s i^2 = (2*s*i*U s)^2 := by
    calc
      _ = I^2 * abs (2*s*i*U s*K)^2 := by unfold decA; grobner
      _ = (2*s*i*U s)^2*(K*I)^2 := by rw [abs_sq]; grobner
      _ = _ := by rw [ki_mul]; grobner
  refine ⟨ha,?_,?_,?_⟩
  · rw [ha]
    rw [V_alt] at hi
    unfold decY
    grobner
  · unfold decA decX decY
    have := congrArg (I * abs (2*s*i*U s*K) * (1-s^2) * ·) hi
    grobner
  · rw [decA,← Semiring.mul_assoc,ki_mul,Semiring.one_mul]
    exact abs_even _

private theorem encode_certificate {x y a s i : F} (hroot : RootLaw (encDen x (x*y)) i)
    (ha : C*a^2 = 1-y^2) (hx : x^2*U s^2 = 4*s^2)
    (ht : a*(1-s^2) = x*y*U s) (hpar : (K*a).val % 2 = 0) (hs : s.val % 2 = 0)
    (hn : a ≠ 0) (hxn : x ≠ 0) : encS x 1 (x*y) i = s := by
  let m := C*x^2*a
  let j := invF m
  have hm : m*j = 1 := inverse (mul_ne (mul_ne (by decide : C ≠ 0) (sq_ne hxn)) hn)
  have hu : encU x (x*y) = m*a := by
    unfold encU; dsimp only [m]; have := congrArg (x^2 * ·) ha; grobner
  have hd : encDen x (x*y) = m^2 := by unfold encDen; rw [hu]; dsimp only [m]; grobner
  have hj : RootLaw (encDen x (x*y)) j := root_witness (by
    rw [hd]; calc
      m^2*j^2 = (m*j)^2 := by grobner
      _ = _ := by rw [hm]; exact (by decide : (1:F)^2=1))
  rw [enc_congr rfl hroot hj]
  have hr : encRatio x (x*y) j = K*a := by
    unfold encRatio
    apply even_unique _ (abs_even _) hpar
    rw [abs_sq,hu]; grobner
  unfold encS; rw [hr]
  have ik : I*(K*a)*1 = a := by
    calc
      _ = (K*I)*a := by grobner
      _ = _ := by rw [ki_mul]; grobner
  rw [ik]
  apply even_unique _ (abs_even _) hs
  rw [abs_sq]
  apply (cancel (sq_ne (one_plus_sq s))).mp
  change U s^2 * (j*x*(a-x*y)*C)^2 = U s^2*s^2
  have diff : U s*(a-x*y) = a*(2*s^2) := by unfold U at ht ⊢; grobner
  have eq : (2*s^2)^2 = s^2 * (x^2*U s^2) := by rw [hx]; grobner
  calc
    _ = (j*x*C)^2 * (U s*(a-x*y))^2 := by grobner
    _ = (j*x*C*a)^2 * (2*s^2)^2 := by rw [diff]; grobner
    _ = U s^2*s^2*(m*j)^2 := by rw [eq]; dsimp only [m]; grobner
    _ = _ := by rw [hm]; grobner

private theorem encode_decoded {s i j : F} (hi : V s*U s^2*i^2 = 1)
    (hj : RootLaw (encDen (decX s i) (decX s i*decY s i)) j) (hs : s.val % 2 = 0) :
    encS (decX s i) 1 (decX s i*decY s i) j = s := by
  obtain ⟨ha,hc,ht,hpar⟩ := decA_spec hi
  have hx := (decode_squares hi).1
  by_cases hz : s = 0
  · subst s
    have xz : decX 0 i = 0 := by
      apply Classical.byContradiction
      intro ne
      exact (mul_ne (sq_ne ne) (sq_ne (one_plus_sq 0))) (hx.trans (by decide))
    rw [xz]
    unfold encS
    apply even_unique _ (abs_even _) rfl
    rw [abs_sq]; grobner
  · have hn : i ≠ 0 := by intro e; rw [e] at hi; apply neg_one_zero; grobner
    have two : (2 : F) ≠ 0 := by decide
    have ne := sq_ne (mul_ne (mul_ne (mul_ne two hz) hn) (one_plus_sq s))
    have an : decA s i ≠ 0 := by intro e; apply ne; change (2*s*i*U s)^2 = 0; rw [← ha,e]; exact (by decide : (0:F)^2=0)
    have xn : decX s i ≠ 0 := by
      intro e; apply mul_ne (by decide : (4:F) ≠ 0) (sq_ne hz)
      rw [← hx,e]; grobner
    exact encode_certificate hj hc hx ht hpar hs an xn

theorem encode_decode {b : Vector UInt8 56} {P : Coords} (h : decode b = some P) : encode P = b := by
  obtain ⟨hc,hs,hi,rfl⟩ := decoded h
  let s := residue (leBytes b)
  let i := (sqrtRatioM1 1 (V s*U s^2)).2
  have chartP : Chart (decodedPoint s i) 1 (decX s i) (decY s i) := by
    simp only [Chart, decodedPoint, affine, scale, Semiring.one_mul]
  obtain ⟨j,hj,enc⟩ := encoding_chart (by decide : (1:F) ≠ 0) chartP
  unfold encode
  rw [enc, encode_decoded hi hj hs]
  change toLEBytes 56 (leBytes b % p) = b
  rw [Nat.mod_eq_of_lt hc, toLEBytes_leBytes]

/-- Homogeneous form of the square root needed to halve an Edwards point. -/
private def HasHalfRoot (T : Coords) := ∃ r : F, r^2 = (Coords.z T)^2 - d*(Coords.x T)^2

private theorem map_spec (t : F) : OnCurve (map t) ∧ HasHalfRoot (map t) := by
  let r := -t^2
  let root := sqrtRatioM1 M ((r+1)*mapU r)
  let v := if root.1 then root.2 else t*root.2
  let sign : F := if root.1 then 1 else -1
  let s := v*(r+1)
  let w := v*s*(r-1)*M + sign
  have hw : w^2 = V s := map_w (map_branch t)
  refine ⟨map_curve hw, ⟨w^2, ?_⟩⟩
  change _ = ((s^2+1)*w)^2-d*(2*abs s*w)^2
  calc
    _ = w^2 * V s := by rw [← hw]; grobner
    _ = _ := by unfold V U d; have := abs_sq s; grobner

theorem map_onCurve (t : F) : OnCurve (map t) := (map_spec t).1

/-- RFC 9496 §5.3.4 splits a uniform 112-byte string into two field inputs. -/
def fromUniformBytes (b : Vector UInt8 112) : Coords :=
  let lo : Vector UInt8 56 := Vector.ofFn fun i => b[i.val]'(by omega)
  let hi : Vector UInt8 56 := Vector.ofFn fun i => b[56+i.val]'(by omega)
  add (map (residue (leBytes lo))) (map (residue (leBytes hi)))

theorem fromUniformBytes_onCurve (b : Vector UInt8 112) : OnCurve (fromUniformBytes b) :=
  add_complete (map_onCurve _) (map_onCurve _)

private theorem product_sq (a b : F) : (a*b)^2 = a^2*b^2 := by grobner

private theorem square_or_neg (a : F) : ∃ r : F, r^2 = a ∨ r^2 = -a := by
  refine ⟨(sqrtRatioM1 a 1).2, ?_⟩
  simpa only [Semiring.one_mul] using ratio_cases a 1 (by decide)

/-- For x nonzero the two possible squared Z coordinates of the half have
product d*x⁴. Since d is nonsquare, one of them is a nonzero square. -/
private theorem half_z {x y n : F} (hx : x ≠ 0) (hn : n^2 = 1-d*x^2)
    (hk : (y*n)^2 = 1-x^2) :
    ∃ m z : F, m^2 = 1-d*x^2 ∧ z ≠ 0 ∧ z^2 = (1+y*m)*(1+m) := by
  let a := (1+y*n)*(1+n)
  let b := (1+y*(-n))*(1+(-n))
  have prod : a*b = d*(x^2)^2 := by
    calc
      _ = (1-(y*n)^2)*(1-n^2) := by dsimp only [a,b]; grobner
      _ = _ := by rw [hk,hn]; grobner
  have ne : a*b ≠ 0 := prod ▸ mul_ne (by decide : d ≠ 0) (sq_ne (sq_ne hx))
  obtain ⟨r,hr⟩ := square_or_neg a
  obtain ⟨s,hs⟩ := square_or_neg b
  rcases hr with hr | hr
  · exact ⟨n,r,hn,fun e => ne (by rw [← hr,e]; grobner),hr⟩
  rcases hs with hs | hs
  · exact ⟨-n,s,by grobner,fun e => ne (by rw [← hs,e]; grobner),hs⟩
  exfalso
  apply nonsquare (r*s*invF (x^2))
  calc
    _ = r^2*s^2*invF (x^2)^2 := by grobner
    _ = d*(x^2*invF (x^2))^2 := by rw [hr,hs]; have := prod; grobner
    _ = _ := by rw [inverse (sq_ne hx)]; grobner

private theorem affine_half_root {P : Coords} {t x y : F} (ht : t ≠ 0)
    (hc : Chart P t x y) (h : HasHalfRoot (P)) :
    ∃ n : F, n^2 = 1-d*x^2 := by
  rw [hc] at h
  obtain ⟨r,hr⟩ := h
  change r^2 = (t*1)^2-d*(t*x)^2 at hr
  refine ⟨r*invF t, ?_⟩
  calc
    _ = r^2 * invF t^2 := by grobner
    _ = (t*invF t)^2*(1-d*x^2) := by rw [hr]; grobner
    _ = _ := by rw [inverse ht]; grobner

/-- With m² = 1 − d*x² and k = y*m, the half has projective coordinates
(x, 1+k, z), where z² = (1+k)*(1+m). The choice in half_z gives z ≠ 0. -/

private theorem even_of_half_root {P : Coords} (hp : OnCurve P) (h : HasHalfRoot P) : IsEven P := by
  obtain ⟨x,y,curveP,chartP⟩ := chart hp
  by_cases hx : x = 0
  · refine ⟨identity, identity_onCurve, ?_⟩
    rw [chartP, double_scaled (by unfold AffineCurve; decide : AffineCurve 0 1) id_chart]
    simp only [DecafEq, scale, affine, sumCoords, hx]
    grobner
  obtain ⟨n,hn⟩ := affine_half_root hp.1 chartP h
  have hk (m : F) (hm : m^2 = 1-d*x^2) : (y*m)^2 = 1-x^2 := by
    unfold AffineCurve at curveP
    calc
      _ = y^2*m^2 := by grobner
      _ = _ := by rw [hm]; grobner
  obtain ⟨m,z,hm,hz,ez⟩ := half_z hx hn (hk n hn)
  let k := y*m
  have ek : k^2 = 1-x^2 := hk m hm
  have sum : x^2+(1+k)^2 = 2*(1+k) := by grobner
  change z^2 = (1+k)*(1+m) at ez
  refine ⟨⟨x,1+k,z⟩, ⟨hz, ?_⟩, ?_⟩
  · change z^2*(x^2+(1+k)^2) = z^4+d*x^2*(1+k)^2
    rw [show z^4 = (z^2)^2 by grobner, ez, sum]
    grobner
  · rw [chartP]
    simp only [DecafEq, double, scale, affine]
    rw [sum, ez]
    dsimp only [k] at *
    grobner

theorem decode_isEven {b : Vector UInt8 56} {P : Coords} (h : decode b = some P) : IsEven P := by
  apply even_of_half_root (decode_onCurve h)
  obtain ⟨_,_,hi,rfl⟩ := decoded h
  let s := residue (leBytes b)
  let i := (sqrtRatioM1 1 (V s*U s^2)).2
  refine ⟨V s*i, ?_⟩
  change (V s*i)^2 = 1^2-d*(decX s i)^2
  have hx := (decode_squares hi).1
  apply (cancel (s := U s^2) (sq_ne (one_plus_sq s))).mp
  calc
    _ = V s*(V s*U s^2*i^2) := by grobner
    _ = U s^2-d*(4*s^2) := by rw [hi]; unfold V d; grobner
    _ = _ := by rw [← hx]; grobner

theorem map_isEven (t : F) : IsEven (map t) :=
  even_of_half_root (map_spec t).1 (map_spec t).2

private theorem decode_witness {s k : F} (hs : s.val % 2 = 0) (hk : V s*U s^2*k^2 = 1) :
    ∃ b Q i, decode b = some Q ∧ V s*U s^2*i^2 = 1 ∧ Chart Q 1 (decX s i) (decY s i) := by
  let b := toLEBytes 56 s.val
  let i := (sqrtRatioM1 1 (V s*U s^2)).2
  have hn : leBytes b = s.val := leBytes_toLEBytes (Nat.lt_trans s.isLt p_lt_bytes)
  have hr : residue s.val = s := Fin.ext (Nat.mod_eq_of_lt s.isLt)
  have ok := ratio_accepts_square hk
  refine ⟨b, decodedPoint s i, i, ?_, (ratio_ok _ _).mp ok, ?_⟩
  · simp only [decode]
    rw [hn, hr, ite_eq_left ⟨s.isLt, isNeg_false.mpr hs, ok⟩]
  · simp only [Chart, decodedPoint, affine, scale, Semiring.one_mul]

private def minusTerm (a b : F) := 1-d*a^2*b^2
private def twiceProduct (a b : F) := 2*a*b*invF (minusTerm a b)

private theorem half_image {a b : F} (hc : AffineCurve a b) (hb : b ≠ 0)
    (par : (K*twiceProduct a b).val % 2 = 0) :
    ∃ bytes Q, decode bytes = some Q ∧ DecafEq (Q) (sumCoords a b a b) := by
  let s := abs (a*invF b)
  let f := minusTerm a b
  let g := a^2+b^2
  have hf : f ≠ 0 := no_scaled_square a b
  have ib := inverse hb
  have einf : f*invF f = 1 := inverse hf
  have ss : s^2*b^2 = a^2 := by
    dsimp only [s]; rw [abs_sq]
    calc
      _ = a^2*(b*invF b)^2 := by grobner
      _ = _ := by rw [ib]; grobner
  have eU : U s*b^2 = g := by unfold U; dsimp only [g]; grobner
  have eD : (1-s^2)*b^2 = b^2-a^2 := by grobner
  have fg : f^2 = g^2+156324*a^2*b^2 := by
    unfold AffineCurve at hc
    dsimp only [g,f,minusTerm]; rw [hc]; unfold d; grobner
  have eV : V s*(b^2)^2 = f^2 := by
    unfold V
    calc
      _ = (U s*b^2)^2+156324*(s^2*b^2)*b^2 := by grobner
      _ = _ := by rw [eU,ss,fg]
  have nu : U s ≠ 0 := one_plus_sq s
  have iu := inverse nu
  have wit : V s*U s^2*(b^2*invF f*invF (U s))^2 = 1 := by
    calc
      _ = (V s*(b^2)^2) * invF f^2 * (U s*invF (U s))^2 := by grobner
      _ = (f*invF f)^2 := by rw [eV,iu]; grobner
      _ = _ := by rw [einf]; rfl
  obtain ⟨bytes,Q,i,ok,hi,chartQ⟩ := decode_witness (s := s) (abs_even _) wit
  refine ⟨bytes,Q,ok,?_⟩
  obtain ⟨ha,_,_,hp⟩ := decA_spec hi
  let A := twiceProduct a b
  have af : A*f = 2*a*b := by
    dsimp only [A,twiceProduct]; change 2*a*b*invF f*f = _
    rw [Semiring.mul_assoc,CommSemiring.mul_comm (invF f),einf,Semiring.mul_one]
  have haV : decA s i^2 * V s = 4*s^2 := by
    rw [ha]
    calc
      _ = 4*s^2*(V s*U s^2*i^2) := by grobner
      _ = _ := by rw [hi]; grobner
  have ea : decA s i^2*f^2 = (2*a*b)^2 := by
    calc
      _ = (decA s i^2*V s)*(b^2)^2 := by rw [← eV]; grobner
      _ = 4*(s^2*b^2)*b^2 := by rw [haV]; grobner
      _ = _ := by rw [ss]; grobner
  have eqA : decA s i = A := by
    have eq : decA s i^2 = A^2 := (cancel (sq_ne hf)).mp (by
      calc
        _ = decA s i^2*f^2 := CommSemiring.mul_comm ..
        _ = (2*a*b)^2 := ea
        _ = (A*f)^2 := congrArg (· ^ 2) af.symm
        _ = f^2*A^2 := (product_sq ..).trans (CommSemiring.mul_comm ..))
    have e := even_unique (x := K*decA s i) (y := K*A) (by rw [product_sq,product_sq,eq]) hp par
    exact (cancel (by decide +kernel : K ≠ 0)).mp e
  rw [chartQ]
  change (1*decX s i)*((1+d*a*b*a*b)*(b*b-a*a)) =
    (1*decY s i)*((1-d*a*b*a*b)*(a*b+b*a))
  have ex : decX s i = A*i*V s := by rw [← eqA]; unfold decX decA; grobner
  have ge : 1+d*a*b*a*b = g := by unfold AffineCurve at hc; dsimp only [g]; grobner
  have fe : 1-d*a*b*a*b = f := by dsimp only [f,minusTerm]; grobner
  rw [ex,ge,fe]
  unfold decY
  apply (cancel (sq_ne (sq_ne hb))).mp
  calc
    _ = A*i*(V s*(b^2)^2)*g*(b^2-a^2) := by grobner
    _ = i*(A*f)*f*(U s*b^2)*((1-s^2)*b^2) := by rw [eV,eU,eD]; grobner
    _ = _ := by rw [af]; grobner

private theorem half_image_either {a b : F} (hc : AffineCurve a b) :
    ∃ bytes Q, decode bytes = some Q ∧ DecafEq (Q) (sumCoords a b a b) := by
  by_cases good : b ≠ 0 ∧ (K*twiceProduct a b).val % 2 = 0
  · exact half_image hc good.1 good.2
  have par_zero {x y : F} (h : x=0 ∨ y=0) : (K*twiceProduct x y).val % 2 = 0 := by
    have e : K*twiceProduct x y = 0 := by
      unfold twiceProduct; rcases h with h | h <;> rw [h] <;> grobner
    rw [e]; rfl
  have ha : a ≠ 0 := by
    intro e
    apply good
    refine ⟨?_,par_zero (Or.inl e)⟩
    intro h
    subst a; subst b
    exact (by unfold AffineCurve; decide : ¬AffineCurve 0 0) hc
  have nc : AffineCurve b (-a) := by unfold AffineCurve at *; grobner
  have ne : -a ≠ 0 := by intro e; apply ha; grobner
  have sign : K*twiceProduct b (-a) = -(K*twiceProduct a b) := by
    unfold twiceProduct
    rw [show minusTerm b (-a) = minusTerm a b by unfold minusTerm; grobner]
    grobner
  have par : (K*twiceProduct b (-a)).val % 2 = 0 := by
    by_cases hb : b=0
    · exact par_zero (Or.inl hb)
    have odd : (K*twiceProduct a b).val % 2 ≠ 0 := fun e => good ⟨hb,e⟩
    have nz' : K*twiceProduct a b ≠ 0 := by intro e; apply odd; rw [e]; rfl
    have h := opposite_parity nz'
    rw [sign]; omega
  obtain ⟨bytes,Q,ok,he⟩ := half_image nc ne par
  refine ⟨bytes,Q,ok,?_⟩
  simp only [DecafEq,sumCoords] at he ⊢
  grobner

/-- Every doubled Edwards point has a decodable representative. Rotating a
half-point by rational four-torsion exchanges the two choices of chart and
selects the decoder's required sign. -/
theorem decode_encode_double {R : Coords} (hr : OnCurve R) :
    ∃ Q, decode (encode (double R)) = some Q ∧ DecafEq Q (double R) := by
  obtain ⟨a,b,hc,hR⟩ := chart hr
  obtain ⟨bytes,Q,hb,he⟩ := half_image_either hc
  have eq : DecafEq Q (double R) := by
    rw [double_scaled hc hR]
    change Coords.x (Q) * (_ * Coords.y (sumCoords a b a b)) =
      Coords.y (Q) * (_ * Coords.x (sumCoords a b a b))
    unfold DecafEq at he
    grobner
  refine ⟨Q,?_,eq⟩
  rw [← encode_decafEq_invariant (decode_onCurve hb) (double_complete hr) eq, encode_decode hb]
  exact hb

/-- Decoding the encoding of an even point preserves its quotient class. -/
theorem decode_encode {P : Coords} (hp : OnCurve P) (he : IsEven P) :
    ∃ Q, decode (encode P) = some Q ∧ DecafEq Q P := by
  obtain ⟨R,hr,h⟩ := he
  obtain ⟨Q,hdec,heq⟩ := decode_encode_double hr
  refine ⟨Q, ?_, decafEq_trans (decode_onCurve hdec) (double_complete hr) hp heq (decafEq_symm h)⟩
  rw [encode_decafEq_invariant hp (double_complete hr) h]
  exact hdec

theorem generator_onCurve : OnCurve generator := double_complete basepoint_onCurve

theorem even_identity : IsEven identity :=
  ⟨identity, identity_onCurve, by unfold DecafEq; decide⟩

theorem even_double {P : Coords} (hp : OnCurve P) : IsEven (double P) :=
  ⟨P, hp, decafEq_refl _⟩

theorem even_generator : IsEven generator := even_double basepoint_onCurve

theorem even_congr {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) (h : DecafEq P Q) :
    IsEven P ↔ IsEven Q := by
  constructor
  · rintro ⟨R, hr, he⟩
    exact ⟨R, hr, decafEq_trans hq hp (double_complete hr) (decafEq_symm h) he⟩
  · rintro ⟨R, hr, he⟩
    exact ⟨R, hr, decafEq_trans hp hq (double_complete hr) h he⟩

private theorem double_add {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q) :
    ProjEq (double (add P Q)) (add (double P) (double Q)) := by
  let A := add P Q
  let B := add P P
  have hA := add_complete hp hq
  have hB := add_complete hp hp
  have h₁ := projEq_symm (add_assoc hA hp hq)
  have h₂ := add_projEq_compat (add_complete hA hp) (add_complete hp (add_complete hq hp)) hq hq
    (add_assoc hp hq hp) (projEq_refl _)
  have h₃ := add_projEq_compat (add_complete hp (add_complete hq hp)) (add_complete hp hA) hq hq
    (add_projEq_compat hp hp (add_complete hq hp) hA (projEq_refl _) add_comm) (projEq_refl _)
  have h₄ := add_projEq_compat (add_complete hp hA) (add_complete hB hq) hq hq
    (projEq_symm (add_assoc hp hp hq)) (projEq_refl _)
  have h₅ := add_assoc hB hq hq
  exact projEq_trans (add_complete hA hA) (double_eq_add_self hA)
    (projEq_trans (add_complete (add_complete hA hp) hq) h₁
      (projEq_trans (add_complete (add_complete hp (add_complete hq hp)) hq) h₂
        (projEq_trans (add_complete (add_complete hp hA) hq) h₃
          (projEq_trans (add_complete (add_complete hB hq) hq) h₄
            (projEq_trans (add_complete hB (add_complete hq hq)) h₅
              (add_projEq_compat hB (double_complete hp) (add_complete hq hq) (double_complete hq)
                (projEq_symm (double_eq_add_self hp)) (projEq_symm (double_eq_add_self hq))))))))

theorem even_add {P Q : Coords} (hp : OnCurve P) (hq : OnCurve Q)
    (ep : IsEven P) (eq : IsEven Q) : IsEven (add P Q) := by
  obtain ⟨R,hr,hR⟩ := ep
  obtain ⟨S,hs,hS⟩ := eq
  have hsum := add_complete (double_complete hr) (double_complete hs)
  have hdouble := double_complete (add_complete hr hs)
  exact ⟨add R S, add_complete hr hs,
    decafEq_trans (add_complete hp hq) hsum hdouble
      (decafEq_add_compat hp (double_complete hr) hq (double_complete hs) hR hS)
      (decafEq_of_projEq hsum hdouble (projEq_symm (double_add hr hs)))⟩

private theorem double_neg (P : Coords) : double (neg P) = neg (double P) := by
  simp only [double, neg, Coords.mk.injEq]
  exact ⟨by grobner, by grobner, by grobner⟩

theorem even_neg {P : Coords} (he : IsEven P) : IsEven (neg P) := by
  obtain ⟨R,hr,h⟩ := he
  exact ⟨neg R, neg_onCurve hr, (double_neg R).symm ▸ decafEq_neg_compat h⟩

theorem even_scalarAction (n : Nat) {P : Coords} (hp : OnCurve P) (he : IsEven P) :
    IsEven (scalarAction n P) := by
  induction n with
  | zero => exact even_identity
  | succ n ih => exact even_add (scalarAction_onCurve n hp) hp ih he

theorem fromUniformBytes_isEven (b : Vector UInt8 112) : IsEven (fromUniformBytes b) :=
  even_add (map_onCurve _) (map_onCurve _) (map_isEven _) (map_isEven _)

private theorem two_scalar {P : Coords} (hp : OnCurve P) : ProjEq (scalarAction 2 P) (double P) :=
  projEq_trans (add_complete hp hp)
    (add_projEq_compat (add_complete identity_onCurve hp) hp hp hp
      (add_identity_left hp) (projEq_refl P)) (projEq_symm (double_eq_add_self hp))

private theorem generator_period : ProjEq (scalarAction q generator) identity := by
  have hb := basepoint_onCurve
  have hq := scalarAction_onCurve q hb
  have h₂ := scalarAction_onCurve 2 hb
  have e := scalarAction_mul 2 q hb
  rw [Nat.mul_comm 2 q] at e
  exact projEq_trans (scalarAction_onCurve q h₂)
    (scalarAction_compat q generator_onCurve h₂ (projEq_symm (two_scalar hb)))
    (projEq_trans (scalarAction_onCurve (q*2) hb) (projEq_symm (scalarAction_mul q 2 hb))
      (projEq_trans (scalarAction_onCurve 2 hq) e
        (projEq_trans (scalarAction_onCurve 2 identity_onCurve)
          (scalarAction_compat 2 hq identity_onCurve basepoint_period) (scalarAction_identity 2))))

/-- The generator has exact order q modulo the rational two-torsion. -/
theorem generator_order_q (n : Nat) : DecafEq (scalarAction n generator) identity ↔ q ∣ n := by
  have hg := generator_onCurve
  have hn := scalarAction_onCurve n hg
  have order := primeOrder hg (by unfold ProjEq; decide +kernel) generator_period
  constructor
  · intro he
    have hdouble : ProjEq (double (scalarAction n generator)) identity := by
      rcases (decafEq_iff_torsion hn identity_onCurve).mp he with h | h
      · exact projEq_trans (double_complete identity_onCurve)
          (double_projEq_compat hn identity_onCurve h) (by unfold ProjEq; decide)
      · exact projEq_trans (double_complete (add_complete identity_onCurve orderTwo_onCurve))
          (double_projEq_compat hn (add_complete identity_onCurve orderTwo_onCurve) h)
          (by unfold ProjEq; decide)
    have h := projEq_trans (scalarAction_onCurve 2 hn) (scalarAction_mul 2 n hg)
      (projEq_trans (double_complete hn) (two_scalar hn) hdouble)
    exact Nat.Coprime.dvd_of_dvd_mul_left (by decide : Nat.Coprime q 2) ((order (2*n)).mp h)
  · intro h
    exact decafEq_of_projEq hn identity_onCurve ((order n).mpr h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
/-- The canonical generator encoding from RFC 9496 Appendix B.1. -/
theorem generator_encoding_rfc :
    encode generator = Vector.ofFn (fun i : Fin 56 => if i.val < 28 then 0x66 else 0x33) := by
  unfold encode encodedField sqrtRatioM1
  decide +kernel

end Curve448Math.Decaf
