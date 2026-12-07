import Curve448Math
import Std

namespace Curve448Math.PrimeP

instance : NeZero p := ⟨Nat.ne_of_gt p_pos⟩

/-! A Lucas primality certificate. A generator of period n−1 enumerates
all nonzero residues modulo n. Each factorization and power in the
certificate is checked in the kernel. -/

private def Prime (n : Nat) := 1 < n ∧ ∀ k, 1 < k → k < n → ¬ k ∣ n

private theorem primeFactor {n : Nat} (hn : 1 < n) : ∃ q, Prime q ∧ q ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : Prime n
    · exact ⟨n, h, Nat.dvd_refl _⟩
    · have : ∃ k, 1 < k ∧ k < n ∧ k ∣ n := by
        apply Classical.byContradiction
        intro contra
        exact h ⟨hn, fun k hk hkn hd => contra ⟨k, hk, hkn, hd⟩⟩
      obtain ⟨k, hk, hkn, hd⟩ := this
      obtain ⟨q, hq, hqk⟩ := ih k hkn hk
      exact ⟨q, hq, Nat.dvd_trans hqk hd⟩

private theorem prime_dvd_mul {q a b : Nat} (hq : Prime q) (hd : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases h : q ∣ b
  · exact Or.inr h
  · have hg : q.gcd b = 1 := by
      have h₁ := Nat.gcd_dvd_left q b
      have h₂ := Nat.gcd_dvd_right q b
      have hp := Nat.gcd_pos_of_pos_left b (Nat.zero_lt_of_lt hq.1)
      have hl := Nat.le_of_dvd (by have := hq.1; omega) h₁
      by_cases eq : q.gcd b = q
      · rw [eq] at h₂
        contradiction
      · apply Classical.byContradiction
        intro ne
        exact hq.2 _ (by omega) (by omega) h₁
    exact Or.inl (by simpa [hg] using Nat.dvd_mul_gcd_iff_dvd_mul.mpr hd)

private theorem factor_mem {q : Nat} (hq : Prime q) (fs : List Nat)
    (hf : ∀ f ∈ fs, Prime f) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => have := Nat.le_of_dvd (by decide : 0 < 1) hd; have := hq.1; omega
  | cons a fs ih =>
    rcases prime_dvd_mul hq hd with ha | ht
    · have hp := hf a (by simp)
      have hl := Nat.le_of_dvd (by have := hp.1; omega) ha
      have : q = a := by
        apply Classical.byContradiction
        intro ne
        exact hp.2 _ hq.1 (by omega) ha
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun f hf' => hf f (by simp [hf'])) ht)

open Lean.Grind

theorem pow_times {α : Type} [Semiring α] (x : α) (a b : Nat) :
    x ^ (a * b) = (x ^ a) ^ b := by
  induction b with
  | zero => simp [Semiring.pow_zero]
  | succ b ih => rw [Nat.mul_succ, Semiring.pow_add, ih, Semiring.pow_succ]

private theorem least {P : Nat → Prop} {e : Nat} (he : P e) :
    ∃ t, P t ∧ ∀ i, P i → t ≤ i := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    by_cases h : ∃ i, i < e ∧ P i
    · obtain ⟨i, hi, hp⟩ := h
      exact ih i hi hp
    · exact ⟨e, he, fun i hp => by
        by_cases hi : i < e
        · exact False.elim (h ⟨i, hi, hp⟩)
        · omega⟩

private theorem period_dvd {n : Nat} [NeZero n] {g : Fin n} {t : Nat}
    (ht : 0 < t) (hperiod : g ^ t = 1)
    (hmin : ∀ i, 0 < i ∧ g ^ i = 1 → t ≤ i) {e : Nat} (he : g ^ e = 1) : t ∣ e := by
  have eq := Nat.mod_add_div e t
  have hrem : g ^ (e % t) = 1 := by
    calc
      _ = g ^ (e % t + t * (e / t)) := by
        rw [Semiring.pow_add, pow_times, hperiod, Semiring.one_pow, Semiring.mul_one]
      _ = 1 := by rw [eq, he]
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : e % t = 0
  · exact hz
  · have := hmin _ ⟨by omega, hrem⟩
    have := Nat.mod_lt e ht
    omega

private def Fermat (n : Nat) [NeZero n] := ∀ x : Fin n, x ≠ 0 → x ^ (n-1) = 1

private theorem lucasFermat {n : Nat} [NeZero n] (hn : 1 < n) (g : Fin n)
    (fs : List Nat) (hf : ∀ f ∈ fs, Prime f) (hprod : fs.prod = n-1)
    (hg : g ^ (n-1) = 1) (hchecks : ∀ q ∈ fs, g ^ ((n-1)/q) ≠ 1) : Fermat n := by
  let e := n-1
  have he : 0 < e := by dsimp [e]; omega
  obtain ⟨t, ⟨ht, hp⟩, hm⟩ := least (P := fun t => 0 < t ∧ g ^ t = 1) ⟨he, hg⟩
  obtain ⟨u, hu⟩ := period_dvd ht hp hm hg
  have hte : t = e := by
    by_cases h : 1 < u
    · obtain ⟨q, hq, v, hv⟩ := primeFactor h
      have eq : e = (t*v)*q := by dsimp [e]; rw [hu, hv]; grind only
      have hqe : q ∣ fs.prod := ⟨t*v, by rw [hprod]; exact eq.trans (Nat.mul_comm ..)⟩
      have bad := hchecks q (factor_mem hq fs hf hqe)
      change g ^ (e / q) ≠ 1 at bad
      rw [eq, Nat.mul_div_cancel _ (Nat.zero_lt_of_lt hq.1), pow_times, hp, Semiring.one_pow] at bad
      contradiction
    · change e = t * u at hu
      rcases u with _ | u
      · simp at hu; omega
      · have : u = 0 := by omega
        simpa [this] using hu.symm
  subst t
  let powers := (List.range e).map (fun i => (g ^ i).val)
  have distinct : powers.Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij eq
    simp only [powers, List.length_map, List.length_range] at hi hj
    simp only [powers, List.getElem_map, List.getElem_range] at eq
    have eq' := congrArg (· * g ^ (e-i)) (Fin.ext eq)
    rw [← Semiring.pow_add, ← Semiring.pow_add,
      show i+(e-i) = e by omega, show j+(e-i) = (j-i)+e by omega,
      Semiring.pow_add, hp, Semiring.mul_one] at eq'
    have := hm (j-i) ⟨by omega, eq'.symm⟩
    omega
  have oneval : (1 : Fin n).val = 1 := Nat.mod_eq_of_lt hn
  have nz : 0 ∉ powers := by
    intro hz
    obtain ⟨i, hi, hzero⟩ := List.mem_map.mp hz
    have hi' := List.mem_range.mp hi
    have hz' : g ^ i = 0 := Fin.ext hzero
    have eq : (1 : Fin n) = 0 := by
      calc
        _ = g ^ (i+(e-i)) := by rw [show i+(e-i) = e by omega, hp]
        _ = 0 := by rw [Semiring.pow_add, hz', Semiring.zero_mul]
    have := congrArg Fin.val eq
    rw [oneval] at this
    contradiction
  intro x hx
  have mem : x.val ∈ powers := by
    apply Classical.byContradiction
    intro h
    have hnodup : (x.val :: 0 :: powers).Nodup := by
      simp [List.nodup_cons, distinct, nz, h, show x.val ≠ 0 from fun h => hx (Fin.ext h)]
    have sublist : x.val :: 0 :: powers ⊆ List.range n := by
      intro a ha
      apply List.mem_range.mpr
      rcases List.mem_cons.mp ha with rfl | ha
      · exact x.isLt
      rcases List.mem_cons.mp ha with rfl | ha
      · omega
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      exact Fin.isLt _
    have := hnodup.length_le_of_subset sublist
    simp [powers, e] at this
    omega
  obtain ⟨i, _, hi⟩ := List.mem_map.mp mem
  rw [← Fin.ext hi, ← pow_times, Nat.mul_comm, pow_times, hg, Semiring.one_pow]

private theorem prime_of_fermat {n : Nat} [NeZero n] (hn : 1 < n) (hf : Fermat n) : Prime n := by
  refine ⟨hn, fun k hk hkn hd => ?_⟩
  let x : Fin n := ⟨k, hkn⟩
  have hx : x ≠ 0 := fun h => by have := congrArg Fin.val h; change k = 0 at this; omega
  have eq := congrArg Fin.val (hf x hx)
  rw [Fin.val_pow] at eq
  change k ^ (n-1) % n = 1 % n at eq
  rw [Nat.mod_eq_of_lt hn] at eq
  have hmod := congrArg (· % k) eq
  rw [Nat.mod_mod_of_dvd _ hd, Nat.mod_eq_of_lt hk] at hmod
  rw [show n-1 = (n-2)+1 by omega, Nat.pow_succ, Nat.mul_mod_left] at hmod
  contradiction

private structure Node where
  n : Nat
  g : Nat
  fs : List Nat

private def Node.check (c : Node) (known : List Nat) : Bool :=
  1 < c.n && c.g < c.n && c.fs.prod == c.n-1 &&
  Nat.powMod c.g (c.n-1) c.n == 1 &&
  c.fs.all (fun f => known.contains f && Nat.powMod c.g ((c.n-1)/f) c.n != 1)

private theorem Node.sound {c : Node} {known : List Nat} (ok : c.check known)
    (hk : ∀ f ∈ known, Prime f) :
    ∃ hn : NeZero c.n, @Fermat c.n hn ∧ Prime c.n := by
  simp only [Node.check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.contains_iff_mem, bne_iff_ne] at ok
  obtain ⟨⟨⟨⟨hn, hgn⟩, hprod⟩, hg⟩, hs⟩ := ok
  letI : NeZero c.n := ⟨by omega⟩
  have oneval : (1 : Fin c.n).val = 1 := Nat.mod_eq_of_lt hn
  have hfer := lucasFermat hn (⟨c.g, hgn⟩ : Fin c.n) c.fs
    (fun f hf => hk f (hs f hf).1) hprod
    (Fin.ext (hg.trans oneval.symm))
    (fun q hq he => (hs q hq).2 ((congrArg Fin.val he).trans oneval))
  exact ⟨inferInstance, hfer, prime_of_fermat hn hfer⟩

private def checkChain (known : List Nat) : List Node → Bool
  | [] => true
  | c :: cs => c.check known && checkChain (c.n :: known) cs

private theorem chain_sound {known : List Nat} (hk : ∀ f ∈ known, Prime f) (cs : List Node)
    (ok : checkChain known cs) (c : Node) (hc : c ∈ cs) :
    ∃ hn : NeZero c.n, @Fermat c.n hn ∧ Prime c.n := by
  induction cs generalizing known with
  | nil => simp at hc
  | cons a cs ih =>
    simp only [checkChain, Bool.and_eq_true] at ok
    obtain ⟨ha, ht⟩ := ok
    have hs := Node.sound ha hk
    rcases List.mem_cons.mp hc with rfl | hc
    · exact hs
    · exact ih (fun f h => by
        rcases List.mem_cons.mp h with rfl | h
        · exact hs.choose_spec.2
        · exact hk _ h) ht hc

private def rootNode : Node :=
  ⟨p, 7, [2, 641, 18287, 196687, 1466449, 2916841, 6700417, 1469495262398780123809,
           167773885276849215533569, 596242599987116128415063, 37414057161322375957408148834323969]⟩

private def certificate : List Node := [
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩,
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨109, 6, [2, 2, 3, 3, 3]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨151, 6, [2, 3, 5, 5]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩,
  ⟨223, 3, [2, 3, 37]⟩,
  ⟨229, 6, [2, 2, 3, 19]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨443, 2, [2, 13, 17]⟩,
  ⟨463, 3, [2, 3, 7, 11]⟩,
  ⟨593, 3, [2, 2, 2, 2, 37]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨641, 3, [2, 2, 2, 2, 2, 2, 2, 5]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨1481, 3, [2, 2, 2, 5, 37]⟩,
  ⟨1549, 2, [2, 2, 3, 3, 43]⟩,
  ⟨1979, 2, [2, 23, 43]⟩,
  ⟨2437, 2, [2, 2, 3, 7, 29]⟩,
  ⟨2531, 2, [2, 5, 11, 23]⟩,
  ⟨2683, 2, [2, 3, 3, 149]⟩,
  ⟨2963, 2, [2, 1481]⟩,
  ⟨6197, 2, [2, 2, 1549]⟩,
  ⟨9749, 2, [2, 2, 2437]⟩,
  ⟨17449, 14, [2, 2, 2, 3, 727]⟩,
  ⟨18287, 5, [2, 41, 223]⟩,
  ⟨47497, 5, [2, 2, 2, 3, 1979]⟩,
  ⟨116989, 10, [2, 2, 3, 9749]⟩,
  ⟨189989, 2, [2, 2, 47497]⟩,
  ⟨196687, 3, [2, 3, 3, 7, 7, 223]⟩,
  ⟨217003, 3, [2, 3, 59, 613]⟩,
  ⟨379979, 2, [2, 189989]⟩,
  ⟨411743, 10, [2, 29, 31, 229]⟩,
  ⟨1466449, 7, [2, 2, 2, 2, 3, 137, 223]⟩,
  ⟨1609403, 2, [2, 23, 59, 593]⟩,
  ⟨2916841, 13, [2, 2, 2, 3, 5, 109, 223]⟩,
  ⟨6700417, 5, [2, 2, 2, 2, 2, 2, 2, 3, 17449]⟩,
  ⟨36753053, 2, [2, 2, 7, 443, 2963]⟩,
  ⟨1255525949, 2, [2, 2, 2683, 116989]⟩,
  ⟨1335912079, 6, [2, 3, 19, 31, 61, 6197]⟩,
  ⟨1764234391, 3, [2, 3, 5, 271, 217003]⟩,
  ⟨3402277943, 5, [2, 7, 151, 1609403]⟩,
  ⟨32061889897, 10, [2, 2, 2, 3, 1335912079]⟩,
  ⟨25136521679249, 3, [2, 2, 2, 2, 7, 7, 32061889897]⟩,
  ⟨97859369123353, 5, [2, 2, 2, 3, 3, 67, 197, 271, 379979]⟩,
  ⟨34741861125639557, 13, [2, 2, 7, 7, 7, 31, 463, 1764234391]⟩,
  ⟨36131535570665139281, 3, [2, 2, 2, 2, 5, 13, 34741861125639557]⟩,
  ⟨1469495262398780123809, 17, [2, 2, 2, 2, 2, 3, 7, 7, 223, 411743, 3402277943]⟩,
  ⟨167773885276849215533569, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 7, 7, 2531, 97859369123353]⟩,
  ⟨596242599987116128415063, 5, [2, 37, 223, 36131535570665139281]⟩,
  ⟨37414057161322375957408148834323969, 23, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 36753053, 1255525949, 25136521679249]⟩,
  rootNode]

private instance : NeZero p := ⟨Nat.ne_of_gt p_pos⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem certificate_ok : checkChain [2] certificate = true := by decide +kernel

private theorem certified : Fermat p ∧ Prime p := by
  have h₂ : Prime 2 := ⟨by decide, by intro k hk hlt; omega⟩
  have h := chain_sound (known := [2]) (by simpa using h₂) certificate certificate_ok rootNode
    (by simp [certificate])
  exact h.choose_spec

theorem p_prime (k : Nat) (hk : 1 < k) (hlt : k < p) : ¬ k ∣ p :=
  certified.2.2 k hk hlt

theorem fermat {x : Fin p} (hx : x ≠ 0) : x ^ (p-1) = 1 := certified.1 x hx

abbrev F := Fin p

def residue (n : Nat) : Fin p := Fin.ofNat p n
theorem residue_eq {a b : Nat} : residue a = residue b ↔ a % p = b % p :=
  Fin.ext_iff

theorem res_add (a b) : residue (a+b) = residue a + residue b := by
  apply Fin.ext
  exact Nat.add_mod ..

theorem res_mul (a b) : residue (a*b) = residue a * residue b := by
  apply Fin.ext
  exact Nat.mul_mod ..

theorem res_pow (a e) : residue (a^e) = residue a ^ e := by
  apply Fin.ext
  rw [Fin.val_pow]
  exact Nat.pow_mod ..

theorem inv_mul {x : Fin p} (hx : x ≠ 0) : x * x ^ (p-2) = 1 := by
  rw [CommSemiring.mul_comm, ← Semiring.pow_succ, show p-2+1 = p-1 by decide, fermat hx]

theorem mul_ne {a b : Fin p} (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  intro hz
  have he := congrArg (· * b ^ (p-2)) hz
  rw [Semiring.mul_assoc, inv_mul hb, Semiring.mul_one, Semiring.zero_mul] at he
  exact ha he

theorem zero_product {a b : Fin p} (h : a*b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · exact Or.inr (Classical.byContradiction fun hb => mul_ne ha hb h)

abbrev d : Fin p := -39081

theorem nonsquare (x : Fin p) : x ^ 2 ≠ d := by
  intro h
  have hx : x ≠ 0 := by
    intro hz
    subst x
    exact (by decide : (0 : Fin p)^2 ≠ d) h
  have euler : d ^ ((p-1)/2) ≠ 1 := by decide +kernel
  apply euler
  rw [← h, ← pow_times, show 2*((p-1)/2) = p-1 by decide, fermat hx]

theorem d_not_square (r : Nat) : (r ^ 2 + 39081) % p ≠ 0 := by
  intro hz
  have eq : residue (r^2 + 39081) = 0 := Fin.ext hz
  rw [res_add, res_pow] at eq
  change residue r ^ 2 + 39081 = 0 at eq
  apply nonsquare (residue r)
  change _ = -(39081 : Fin p)
  grobner

theorem opposite_parity {a : Fin p} (ha : a ≠ 0) :
    (-a).val % 2 ≠ a.val % 2 := by
  rw [Fin.val_neg, ite_eq_right ha]
  have h := a.isLt
  unfold p at *
  omega

theorem cancel {s x y : F} (hs : s ≠ 0) : s*x = s*y ↔ x = y := by
  constructor
  · intro h
    have e : s*(x-y) = 0 := by grobner
    rcases zero_product e with h | h
    · contradiction
    · grobner
  · rintro rfl
    rfl

theorem square_eq {x y : F} (h : x^2 = y^2) : x = y ∨ x = -y := by
  have e : (x-y)*(x+y) = 0 := by grobner
  rcases zero_product e with e | e
  · exact Or.inl (by grobner)
  · exact Or.inr (by grobner)

def abs (x : F) : F := if x.val % 2 = 1 then -x else x

theorem abs_cases (x : F) : abs x = x ∨ abs x = -x := by
  unfold abs
  split <;> simp_all

theorem abs_sq (x : F) : (abs x)^2 = x^2 := by
  rcases abs_cases x with h | h <;> rw [h] <;> grobner

theorem abs_even (x : F) : (abs x).val % 2 = 0 := by
  unfold abs
  split
  · rename_i h
    have hn : x ≠ 0 := by rintro rfl; contradiction
    have := opposite_parity hn
    omega
  · omega

theorem even_unique {x y : F} (h : x^2 = y^2) (hx : x.val % 2 = 0)
    (hy : y.val % 2 = 0) : x = y := by
  rcases square_eq h with e | e
  · exact e
  · by_cases hz : y = 0
    · subst y
      grobner
    · have := opposite_parity hz
      rw [e] at hx
      omega

theorem abs_eq {x y : F} (h : x^2 = y^2) : abs x = abs y :=
  even_unique (by rw [abs_sq, abs_sq, h]) (abs_even x) (abs_even y)

def isNeg (x : F) : Bool := x.val % 2 == 1

theorem isNeg_false {x : F} : isNeg x = false ↔ x.val % 2 = 0 := by
  simp only [isNeg, beq_eq_false_iff_ne]
  omega

theorem inv_zero : (0 : F) ^ (p-2) = 0 := by
  change (0 : F)^((p-3)+1) = 0
  rw [Semiring.pow_succ, Semiring.mul_zero]

theorem sq_ne {x : F} (hx : x ≠ 0) : x^2 ≠ 0 := by
  rw [Semiring.pow_two]
  exact mul_ne hx hx

theorem minus_one_nonsquare (x : F) : x^2 ≠ -1 := by
  intro h
  have hx : x ≠ 0 := by
    rintro rfl
    exact (by decide : (0 : F)^2 ≠ -1) h
  have e := fermat hx
  rw [show p-1 = 2*((p-1)/2) by decide, pow_times, h] at e
  exact (by decide +kernel : (-1 : F)^((p-1)/2) ≠ 1) e

theorem one_plus_sq (x : F) : 1 + x^2 ≠ 0 := by
  intro h
  exact minus_one_nonsquare x (by grobner)

/-- RFC 9496 §5.2. -/
def sqrtRatioM1 (u v : F) : Bool × F :=
  let r := u * (u*v)^((p-3)/4)
  (v*r^2 == u, abs r)

theorem ratio_ok (u v : F) :
    (sqrtRatioM1 u v).1 = true ↔ v * (sqrtRatioM1 u v).2 ^ 2 = u := by
  simp only [sqrtRatioM1, abs_sq, beq_iff_eq]

theorem ratio_zero_u (v : F) : sqrtRatioM1 0 v = (true, 0) := by
  simp [sqrtRatioM1, Semiring.zero_mul, Semiring.mul_zero, abs, show (0:F)^2 = 0 by decide]

theorem ratio_zero_v (u : F) : sqrtRatioM1 u 0 = (0 == u, 0) := by
  have h : (0 : F)^((p-3)/4) = 0 := by
    change (0 : F)^(((p-3)/4-1)+1) = 0
    rw [Semiring.pow_succ, Semiring.mul_zero]
  simp only [sqrtRatioM1, Semiring.mul_zero, h, abs]
  rfl

attribute [local irreducible] sqrtRatioM1

theorem ratio_cases (u v : F) (hv : v ≠ 0) :
    let r := (sqrtRatioM1 u v).2
    v*r^2 = u ∨ v*r^2 = -u := by
  by_cases hu : u = 0
  · subst u
    exact Or.inl ((ratio_ok 0 v).mp (by simp [ratio_zero_u]))
  let a := u*v
  let e := (p-3)/4
  have hpow : (a*(a^e)^2)^2 = 1 := by
    have h : (a*(a^e)^2)^2 = a^((e*2+1)*2) := by
      rw [pow_times, Semiring.pow_succ a (e*2), pow_times]
      grobner
    rw [h, show (e*2+1)*2 = p-1 by decide, fermat (mul_ne hu hv)]
  unfold sqrtRatioM1
  change v*(abs (u*a^e))^2 = u ∨ v*(abs (u*a^e))^2 = -u
  rw [abs_sq, show v*(u*a^e)^2 = u*(a*(a^e)^2) by dsimp [a]; grobner]
  rcases square_eq (y := 1) (hpow.trans (by decide)) with h | h
  · left; rw [h, Semiring.mul_one]
  · right; rw [h]; grobner

theorem ratio_accepts_square {u v k : F} (hk : v*k^2 = u) :
    (sqrtRatioM1 u v).1 = true := by
  by_cases hu : u = 0
  · rw [hu, ratio_zero_u]
  have hv : v ≠ 0 := by rintro rfl; exact hu (hk.symm.trans (Semiring.zero_mul _))
  let r := (sqrtRatioM1 u v).2
  rcases ratio_cases u v hv with h | h
  · exact (ratio_ok u v).mpr h
  exfalso
  apply minus_one_nonsquare (v*k*r*u^(p-2))
  change v*r^2 = -u at h
  calc
    _ = (v*k^2)*(v*r^2)*(u^(p-2))^2 := by grobner
    _ = -((u*u^(p-2))^2) := by rw [hk,h]; grobner
    _ = _ := by rw [inv_mul hu]; decide

theorem sqrtRatioM1_spec (u v : F) :
    let (square, r) := sqrtRatioM1 u v
    (square = true ↔ ∃ x : F, v*x^2 = u) ∧
    (square = true → v*r^2 = u) ∧
    (square = false → v ≠ 0 → v*r^2 = -u) ∧
    isNeg r = false ∧
    (u = 0 → square = true ∧ r = 0) ∧
    (v = 0 → u ≠ 0 → square = false ∧ r = 0) := by
  change _ ∧ _ ∧ _ ∧ isNeg (sqrtRatioM1 u v).2 = false ∧ _ ∧ _
  refine ⟨⟨fun h => ⟨_, (ratio_ok u v).mp h⟩, fun ⟨_, hx⟩ => ratio_accepts_square hx⟩,
    (ratio_ok u v).mp, ?_, (by unfold sqrtRatioM1; exact isNeg_false.mpr (abs_even _)), ?_, ?_⟩
  · intro hf hv
    rcases ratio_cases u v hv with h | h
    · exact Bool.noConfusion (hf.symm.trans ((ratio_ok u v).mpr h))
    · exact h
  · rintro rfl; rw [ratio_zero_u]; exact ⟨rfl, rfl⟩
  · rintro rfl hu; rw [ratio_zero_v]; exact ⟨beq_eq_false_iff_ne.mpr (Ne.symm hu), rfl⟩

end Curve448Math.PrimeP
