import Curve448Core.FieldProofs

/-! Refinement of the remaining field operations extracted from `field.rs`. -/

open Aeneas Aeneas.Std Result ControlFlow
open Curve448Math (p)
open Curve448Math.PrimeP
open curve448 curve448.field

namespace Curve448Core.FieldCompleteProofs

open Curve448Core.FieldProofs

export FieldProofs (array_ext_of_reads array_write_loop_spec bytesToNat rust_conditional_select_spec
  rust_zero_valid subtract_modulus_spec)

set_option maxRecDepth 10000
set_option maxHeartbeats 800000

theorem rust_from_bytes_canonical_spec (bs : Array U8 56#usize) :
    ∃ opt, FieldElement.from_bytes_canonical bs = ok opt ∧
      (opt.flag = 1#u8 ↔ bytesToNat bs < p) ∧
      (bytesToNat bs < p → ValidRust opt.value ∧ toNatRust opt.value % p = bytesToNat bs) ∧
      ValidRust opt.value ∧ (opt.flag = 0#u8 ∨ opt.flag = 1#u8) := by
  obtain ⟨a, ea, ha, la⟩ := rust_from_bytes_mod_p_spec bs
  obtain ⟨d, c, ed, _, hc, hbit, _⟩ := subtract_modulus_spec a ha
  refine ⟨⟨a, c⟩, ?_, ?_, ?_, ha, hbit⟩
  · simp only [FieldElement.from_bytes_canonical, ea, ed, bind_ok, subtle.CtOption.new]
    rfl
  · simpa only [la] using hc
  · intro h
    exact ⟨ha, by change toNatRust a % p = bytesToNat bs; rw [la, Nat.mod_eq_of_lt h]⟩

theorem rust_one_spec :
    ∃ r, FieldElement.ONE = ok r ∧ ValidRust r ∧ toField r = 1 := by
  obtain ⟨r, hr, hv, hn⟩ := rust_from_u64_spec 1#u64
  exact ⟨r, by simpa only [FieldElement.ONE] using hr, hv, by rw [toField, hn]; rfl⟩

@[simp] theorem rust_add_trait (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithAddFieldElementFieldElement.add a b = FieldElement.add a b := rfl
@[simp] theorem rust_sub_trait (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithSubFieldElementFieldElement.sub a b = FieldElement.sub a b := rfl
@[simp] theorem rust_mul_trait (a b : FieldElement) :
    FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul a b = FieldElement.mul a b := rfl
@[simp] theorem rust_neg_trait (a : FieldElement) :
    FieldElement.Insts.CoreOpsArithNegFieldElement.neg a = FieldElement.neg a := rfl
@[simp] theorem rust_add_ref_trait (a b : FieldElement) :
    Shared0FieldElement.Insts.CoreOpsArithAddShared0FieldElementFieldElement.add a b =
      FieldElement.add a b := rfl
@[simp] theorem rust_sub_ref_trait (a b : FieldElement) :
    Shared0FieldElement.Insts.CoreOpsArithSubShared0FieldElementFieldElement.sub a b =
      FieldElement.sub a b := rfl
@[simp] theorem rust_mul_ref_trait (a b : FieldElement) :
    Shared0FieldElement.Insts.CoreOpsArithMulFieldElementFieldElement.mul a b =
      FieldElement.mul a b := rfl

/-! ### Choice-valued comparisons -/

private theorem choice_and (b c : Bool) :
    ((if b then 1#u8 else 0#u8) &&& (if c then 1#u8 else 0#u8)) =
      (if b && c then 1#u8 else 0#u8) := by
  cases b <;> cases c <;> rfl

private theorem fold_eq_spec {T : Type} [DecidableEq T] (inst : subtle.ConstantTimeEq T)
    (cmp : ∀ x y, inst.ct_eq x y = ok (if x = y then 1#u8 else 0#u8))
    (xs ys : List T) (hlen : xs.length = ys.length) (flag : Bool) :
    (xs.zip ys).foldlM (fun acc (x, y) => do
      let eq ← inst.ct_eq x y
      ok (acc &&& eq)) (if flag then 1#u8 else 0#u8) =
        ok (if flag && decide (xs = ys) then 1#u8 else 0#u8) := by
  induction xs generalizing ys flag with
  | nil =>
    cases ys with
    | nil => cases flag <;> rfl
    | cons => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.zip_cons_cons, List.foldlM_cons, cmp, bind_ok]
      have h : (if x = y then 1#u8 else 0#u8) = (if decide (x = y) then 1#u8 else 0#u8) := by simp
      rw [h, choice_and]
      have tail := ih ys hlen (flag && decide (x = y))
      simp only [cmp, bind_ok] at tail
      simp only [bind_tc_ok]
      rw [tail]
      simp [Bool.and_assoc]

theorem array_ct_eq_spec {T : Type} [DecidableEq T] {n : Usize} (inst : subtle.ConstantTimeEq T)
    (cmp : ∀ x y, inst.ct_eq x y = ok (if x = y then 1#u8 else 0#u8))
    (a b : Array T n) :
    Slice.Insts.SubtleConstantTimeEq.ct_eq inst a.to_slice b.to_slice =
      ok (if a = b then 1#u8 else 0#u8) := by
  unfold Slice.Insts.SubtleConstantTimeEq.ct_eq
  simp only [Array.val_to_slice, Array.property, bne_self_eq_false, Bool.false_eq_true,
    ite_false]
  simpa only [Bool.true_and, Bool.true_eq_false, eq_self, ite_true, decide_eq_true_eq, ← Array.eq_iff] using
    fold_eq_spec inst cmp a.val b.val (by simp) true

theorem rust_ct_eq_spec (a b : FieldElement) (ha : ValidRust a) (hb : ValidRust b) :
    FieldElement.Insts.SubtleConstantTimeEq.ct_eq a b =
      ok (if toField a = toField b then 1#u8 else 0#u8) := by
  obtain ⟨x, ex, hx, _, nx⟩ := rust_canonical_spec a ha
  obtain ⟨y, ey, hy, _, ny⟩ := rust_canonical_spec b hb
  have same : x = y ↔ toNatRust x = toNatRust y := by
    constructor
    · exact congrArg toNatRust
    · intro h
      exact canonical_digits hx hy h
  have cmp (x y : U64) :
      _root_.U64.Insts.SubtleConstantTimeEq.ct_eq x y = ok (if x = y then 1#u8 else 0#u8) := by
    simp [_root_.U64.Insts.SubtleConstantTimeEq.ct_eq, beq_iff_eq]
  simp only [FieldElement.Insts.SubtleConstantTimeEq.ct_eq, ex, ey, lift, bind_ok,
    array_ct_eq_spec curve448.U64.Insts.SubtleConstantTimeEq cmp, same, nx, ny]
  simp only [show toField a = toField b ↔ toNatRust a % p = toNatRust b % p from residue_eq]

theorem rust_is_zero_spec (a : FieldElement) (ha : ValidRust a) :
    FieldElement.is_zero a = ok (if toField a = 0 then 1#u8 else 0#u8) := by
  rw [FieldElement.is_zero, rust_ct_eq_spec a FieldElement.ZERO ha rust_zero_valid,
    rust_zero_field]

theorem rust_is_negative_spec (a : FieldElement) (ha : ValidRust a) :
    FieldElement.is_negative a = ok (if (toField a).val % 2 = 1 then 1#u8 else 0#u8) := by
  obtain ⟨r, er, _, _, nr⟩ := rust_canonical_spec a ha
  have parity : r[0]!.val % 2 = toNatRust a % p % 2 :=
    (toNatRust_parity r).symm.trans (congrArg (· % 2) nr)
  have mask : (r[0]!.val &&& 1) = r[0]!.val % 2 := Nat.and_two_pow_sub_one_eq_mod _ 1
  simp only [FieldElement.is_negative, er, index_ok r 0#usize (by decide), lift, bind_ok,
    subtle.Choice.Insts.CoreConvertFromU8.from]
  apply congrArg ok
  apply UScalar.eq_of_val_eq
  change (r[0]!.val &&& 1) % 256 = (if (toField a).val % 2 = 1 then 1#u8 else 0#u8).val
  rw [mask, parity, toField_val]
  by_cases h : toNatRust a % p % 2 = 1
  · rw [ite_eq_left h, h]; rfl
  · rw [ite_eq_right h, Nat.mod_two_ne_one.mp h]; rfl

/-! ### Conditional operations -/

theorem rust_conditional_assign_spec (a b : FieldElement) (choice : U8)
    (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, subtle.ConditionallySelectable.conditional_assign.default
        FieldElement.Insts.SubtleConditionallySelectable a b choice = ok r ∧
      ValidRust r ∧ (choice = 0#u8 → r = a) ∧ (choice = 1#u8 → r = b) :=
  rust_conditional_select_spec a b choice ha hb

theorem rust_conditional_swap_spec (a b : FieldElement) (choice : U8)
    (ha : ValidRust a) (hb : ValidRust b) :
    ∃ r, subtle.ConditionallySelectable.conditional_swap.default
        FieldElement.Insts.SubtleConditionallySelectable a b choice = ok r ∧
      ValidRust r.1 ∧ ValidRust r.2 ∧ (choice = 0#u8 → r = (a, b)) ∧
      (choice = 1#u8 → r = (b, a)) := by
  obtain ⟨x, ex, hx, x0, x1⟩ := rust_conditional_assign_spec a b choice ha hb
  obtain ⟨y, ey, hy, y0, y1⟩ := rust_conditional_assign_spec b a choice hb ha
  exact ⟨(x, y), by simp only [subtle.ConditionallySelectable.conditional_swap.default,
    show FieldElement.Insts.SubtleConditionallySelectable.conditional_select a b choice = ok x from ex,
    show FieldElement.Insts.SubtleConditionallySelectable.conditional_select b a choice = ok y from ey,
    bind_ok], hx, hy, fun h => Prod.ext (x0 h) (y0 h), fun h => Prod.ext (x1 h) (y1 h)⟩

theorem rust_ct_abs_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.ct_abs a = ok r ∧ ValidRust r ∧ toField r = Curve448Math.PrimeP.abs (toField a) := by
  obtain ⟨b, eb, hb, lb⟩ := rust_neg_spec a ha
  let c : U8 := if (toField a).val % 2 = 1 then 1#u8 else 0#u8
  obtain ⟨r, er, hr, zero, one⟩ := rust_conditional_select_spec a b c ha hb
  refine ⟨r, by simp only [FieldElement.ct_abs, eb, rust_is_negative_spec a ha, bind_ok]; exact er,
    hr, ?_⟩
  unfold Curve448Math.PrimeP.abs
  by_cases h : (toField a).val % 2 = 1
  · rw [one (ite_eq_left h), lb, ite_eq_left h]
  · rw [zero (ite_eq_right h), ite_eq_right h]

/-! ### Repeated squaring, the addition chain, and inversion -/

open Lean.Grind (Semiring)

private theorem square_loop_spec (n i : Usize) (a : FieldElement)
    (hi : i.val ≤ n.val) (ha : ValidRust a) :
    ∃ r, FieldElement.square_n_loop n a i = ok r ∧ ValidRust r ∧
      toField r = toField a ^ (2 ^ (n.val - i.val)) := by
  unfold FieldElement.square_n_loop
  generalize hm : n.val - i.val = m
  induction m generalizing i a with
  | zero =>
    have stop : ¬ i < n := by change ¬ i.val < n.val; omega
    exact ⟨a, loop_last (by simp only [FieldElement.square_n_loop.body, stop, ite_false]), ha, by
      rw [Nat.pow_zero, Semiring.pow_one]⟩
  | succ m ih =>
    have ilt : i.val < n.val := by omega
    have bound : i.val + 1 < 2 ^ UScalarTy.Usize.numBits :=
      Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ n.val) n.bv.isLt
    let j : Usize := UScalar.ofNatCore (i.val + 1) bound
    have jv : j.val = i.val + 1 := rfl
    obtain ⟨s, es, hs, ls⟩ := rust_square_spec a ha
    obtain ⟨r, er, hr, lr⟩ := ih j s (by omega) hs (by omega)
    refine ⟨r, loop_next (y := (s, j)) ?_ er, hr, ?_⟩
    · simp only [FieldElement.square_n_loop.body, show i < n from ilt, ite_true, es,
        bind_ok, add_ok i 1#usize bound, j]
      rfl
    · rw [lr, ls, ← pow_times, Nat.pow_succ, Nat.mul_comm]

theorem rust_square_n_spec (a : FieldElement) (n : Usize) (ha : ValidRust a) :
    ∃ r, FieldElement.square_n a n = ok r ∧ ValidRust r ∧
      toField r = toField a ^ (2 ^ n.val) := by
  simpa only [show (0#usize).val = 0 from rfl, Nat.sub_zero] using square_loop_spec n 0#usize a (Nat.zero_le _) ha

theorem rust_pow_p_minus_3_div_4_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.pow_p_minus_3_div_4 a = ok r ∧ ValidRust r ∧
      toField r = toField a ^ ((p - 3) / 4) := by
  obtain ⟨s1, es1, hs1, ls1⟩ := rust_square_spec a ha
  obtain ⟨x2, e2, h2, l2⟩ := rust_mul_spec s1 a hs1 ha
  obtain ⟨s2, es2, hs2, ls2⟩ := rust_square_spec x2 h2
  obtain ⟨x3, e3, h3, l3⟩ := rust_mul_spec s2 a hs2 ha
  obtain ⟨s3, es3, hs3, ls3⟩ := rust_square_n_spec x3 3#usize h3
  obtain ⟨x6, e6, h6, l6⟩ := rust_mul_spec s3 x3 hs3 h3
  obtain ⟨s6, es6, hs6, ls6⟩ := rust_square_n_spec x6 3#usize h6
  obtain ⟨x9, e9, h9, l9⟩ := rust_mul_spec s6 x3 hs6 h3
  obtain ⟨s9, es9, hs9, ls9⟩ := rust_square_n_spec x9 9#usize h9
  obtain ⟨x18, e18, h18, l18⟩ := rust_mul_spec s9 x9 hs9 h9
  obtain ⟨s18, es18, hs18, ls18⟩ := rust_square_n_spec x18 9#usize h18
  obtain ⟨x27, e27, h27, l27⟩ := rust_mul_spec s18 x9 hs18 h9
  obtain ⟨s27, es27, hs27, ls27⟩ := rust_square_n_spec x27 27#usize h27
  obtain ⟨x54, e54, h54, l54⟩ := rust_mul_spec s27 x27 hs27 h27
  obtain ⟨s54, es54, hs54, ls54⟩ := rust_square_n_spec x54 54#usize h54
  obtain ⟨x108, e108, h108, l108⟩ := rust_mul_spec s54 x54 hs54 h54
  obtain ⟨s108, es108, hs108, ls108⟩ := rust_square_n_spec x108 3#usize h108
  obtain ⟨x111, e111, h111, l111⟩ := rust_mul_spec s108 x3 hs108 h3
  obtain ⟨s111, es111, hs111, ls111⟩ := rust_square_n_spec x111 111#usize h111
  obtain ⟨x222, e222, h222, l222⟩ := rust_mul_spec s111 x111 hs111 h111
  obtain ⟨s222, es222, hs222, ls222⟩ := rust_square_spec x222 h222
  obtain ⟨x223, e223, h223, l223⟩ := rust_mul_spec s222 a hs222 ha
  obtain ⟨s223, es223, hs223, ls223⟩ := rust_square_n_spec x223 223#usize h223
  obtain ⟨r, er, hr, lr⟩ := rust_mul_spec s223 x222 hs223 h222
  refine ⟨r, ?_, hr, ?_⟩
  · simp only [FieldElement.pow_p_minus_3_div_4, es1, e2, es2, e3, es3, e6,
      es6, e9, es9, e18, es18, e27, es27, e54, es54, e108, es108,
      e111, es111, e222, es222, e223, es223, er, bind_ok]
  · have append (x : F) (i n j : Nat) : (x^i)^n * x^j = x^(i*n+j) := by
      rw [← pow_times, Semiring.pow_add]
    have append_base (x : F) (i : Nat) : (x^i)^2 * x = x^(i*2+1) :=
      (congrArg (· * x) (pow_times x i 2).symm).trans (Semiring.pow_succ x (i*2)).symm
    have mul_base (x : F) (i : Nat) : x^i * x = x^(i+1) :=
      (Semiring.pow_succ x i).symm
    rw [lr, ls223, l223, ls222, l222, ls111, l111, ls108, l108, ls54, l54, ls27,
      l27, ls18, l18, ls9, l9, ls6, l6, ls3, l3, ls2, l2, ls1]
    simp only [append_base, append, mul_base]
    congr 1

theorem rust_invert_spec (a : FieldElement) (ha : ValidRust a) :
    ∃ r, FieldElement.invert a = ok r ∧ ValidRust r ∧
      toField r = toField a ^ (p - 2) ∧
      (toField a ≠ 0 → toField a * toField r = 1) ∧
      (toField a = 0 → toField r = 0) := by
  obtain ⟨x, ex, hx, lx⟩ := rust_pow_p_minus_3_div_4_spec a ha
  obtain ⟨s, es, hs, ls⟩ := rust_square_n_spec x 2#usize hx
  obtain ⟨r, er, hr, lr⟩ := rust_mul_spec s a hs ha
  have eq : toField r = toField a ^ (p - 2) := by
    rw [lr, ls, lx, ← pow_times, ← Semiring.pow_succ]
    congr 1
  exact ⟨r, by simp only [FieldElement.invert, ex, es, er, bind_ok], hr, eq,
    fun h => by rw [eq]; exact Curve448Math.PrimeP.inv_mul h, fun h => by rw [eq, h, Curve448Math.PrimeP.inv_zero]⟩

/-! ### Chunked batch inversion -/

private def nonzeroValue (a : FieldElement) : Fin p :=
  if toField a = 0 then 1 else toField a

private theorem nonzeroValue_ne (a : FieldElement) : nonzeroValue a ≠ 0 := by
  unfold nonzeroValue
  split
  · decide
  · assumption

private def prefixProduct (chunk : Slice FieldElement) : Nat → Fin p
  | 0 => 1
  | i + 1 => prefixProduct chunk i * nonzeroValue chunk.val[i]!

private theorem prefixProduct_ne (chunk : Slice FieldElement) (i : Nat) :
    prefixProduct chunk i ≠ 0 := by
  induction i with
  | zero => change (1 : Fin p) ≠ 0; decide
  | succ i ih => exact Curve448Math.PrimeP.mul_ne ih (nonzeroValue_ne _)

private theorem slice_index_ok {α : Type} [Inhabited α] (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) : Slice.index_usize s i = ok s.val[i.val]! := by
  simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h,
    getElem!_pos s.val i.val h]

private theorem select_nonzero (oneEl a : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1) (ha : ValidRust a) :
    ∃ x c, FieldElement.is_zero a = ok c ∧
      FieldElement.Insts.SubtleConditionallySelectable.conditional_select a oneEl c = ok x ∧
      ValidRust x ∧ toField x = nonzeroValue a ∧
      c = (if toField a = 0 then 1#u8 else 0#u8) := by
  let c : U8 := if toField a = 0 then 1#u8 else 0#u8
  obtain ⟨x, ex, hx, e0, e1⟩ := rust_conditional_select_spec a oneEl c ha hone
  refine ⟨x, c, ?_, ex, hx, ?_, rfl⟩
  · simpa only [c] using rust_is_zero_spec a ha
  · by_cases h : toField a = 0
    · rw [e1 (ite_eq_left h), eone, nonzeroValue, ite_eq_left h]
    · rw [e0 (ite_eq_right h), nonzeroValue, ite_eq_right h]

private def PrefixesMatch (chunk : Slice FieldElement) (buf : Array FieldElement 64#usize)
    (i : Nat) : Prop :=
  ∀ j < i, ValidRust buf[j]! ∧ toField buf[j]! = prefixProduct chunk j

private theorem batch_prefixes (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (chunk : Slice FieldElement) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array FieldElement 64#usize) (i : Usize) (hi : i.val ≤ len.val)
    (product : FieldElement) (hp : ValidRust product)
    (ep : toField product = prefixProduct chunk i.val)
    (hm : PrefixesMatch chunk buf i.val) :
    ∃ buf' product', FieldElement.batch_invert_loop0_loop0 oneEl buf len chunk product i =
      ok (buf', product', len) ∧ ValidRust product' ∧
      toField product' = prefixProduct chunk len.val ∧ PrefixesMatch chunk buf' len.val := by
  by_cases h : i.val < len.val
  · have hic : i.val < chunk.val.length := by omega
    obtain ⟨x, c, ez, ex, hx, nx, _⟩ := select_nonzero oneEl chunk.val[i.val]!
      hone eone (hv _ hic)
    obtain ⟨product', eprod, hprod, nprod⟩ := rust_mul_spec product x hp hx
    let buf' := buf.set i product
    let j := Usize.ofNatCore (i.val + 1)
      (Nat.lt_of_le_of_lt (by omega : i.val + 1 ≤ len.val) len.bv.isLt)
    have hj : j.val = i.val + 1 := rfl
    have hm' : PrefixesMatch chunk buf' j.val := by
      intro k hk
      by_cases eq : i.val = k
      · subst k
        have index : i.val < (64#usize).val := by change i.val < 64; omega
        rw [show buf'[i.val]! = product from read_set _ _ _ _ rfl index]
        exact ⟨hp, ep⟩
      · have ek : buf'[k]! = buf[k]! := by
          simp only [buf', Array.getElem!_Nat_set_ne _ _ _ _ eq]
        rw [ek]
        exact hm _ (by omega)
    obtain ⟨out, final, er, hf, ef, mf⟩ := batch_prefixes oneEl hone eone chunk hv
      len hlen hcap buf' j (by omega) product' hprod
      (by rw [nprod, ep, nx, hj, prefixProduct]) hm'
    refine ⟨out, final, ?_, hf, ef, mf⟩
    unfold FieldElement.batch_invert_loop0_loop0 at er ⊢
    apply loop_next (y := (buf', product', j)) _ er
    have index : i.val < (64#usize).val := by change i.val < 64; omega
    simp only [FieldElement.batch_invert_loop0_loop0.body, show i < len from h, ite_true,
      update_ok buf i product index, slice_index_ok _ _ hic, ez, ex, bind_ok,
      FieldElement.Insts.CoreOpsArithMulAssignFieldElement.mul_assign, eprod,
      show i + 1#usize = ok j from add_ok i 1#usize j.bv.isLt, buf']
  · have ei : i = len := UScalar.eq_of_val_eq (by omega)
    subst i
    refine ⟨buf, product, ?_, hp, ep, hm⟩
    unfold FieldElement.batch_invert_loop0_loop0
    apply loop_last
    unfold FieldElement.batch_invert_loop0_loop0.body
    exact ite_eq_right (lt_irrefl len)
termination_by len.val - i.val
decreasing_by change len.val - (i.val+1) < len.val - i.val; omega

private def IsInverse (a b : FieldElement) : Prop :=
  ValidRust b ∧ toField b = toField a ^ (p-2)

private theorem batch_suffix (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (original : Slice FieldElement)
    (hv : ∀ j < original.val.length, ValidRust original.val[j]!)
    (hcap : original.val.length ≤ 64)
    (buf : Array FieldElement 64#usize) (hm : PrefixesMatch original buf original.val.length)
    (chunk : Slice FieldElement) (hlen : chunk.val.length = original.val.length)
    (i : Usize) (hi : i.val ≤ original.val.length)
    (inverse : FieldElement) (hinv : ValidRust inverse)
    (einv : toField inverse * prefixProduct original i.val = 1)
    (head : ∀ j < i.val, chunk.val[j]! = original.val[j]!)
    (tail : ∀ j, i.val ≤ j → j < original.val.length →
      IsInverse original.val[j]! chunk.val[j]!) :
    ∃ out, FieldElement.batch_invert_loop0_loop1 oneEl buf chunk i inverse = ok out ∧
      out.val.length = original.val.length ∧
      ∀ j < original.val.length, IsInverse original.val[j]! out.val[j]! := by
  by_cases h : 0 < i.val
  · let k := Usize.ofNatCore (i.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le ..) i.bv.isLt)
    have hk : k.val = i.val - 1 := rfl
    have hk' : k.val + 1 = i.val := by omega
    have hko : k.val < original.val.length := by omega
    have hkc : k.val < chunk.val.length := by omega
    have ek : i - 1#usize = ok k := sub_ok _ _ (by change 1 ≤ i.val; omega)
    have read := (slice_index_ok chunk k hkc).trans
      (congrArg ok (head _ (by omega)))
    obtain ⟨x, c, ez, ex, hx, nx, ec⟩ := select_nonzero oneEl original.val[k.val]!
      hone eone (hv _ hko)
    obtain ⟨hpre, epre⟩ := hm _ hko
    obtain ⟨r, er, hr, nr⟩ := rust_mul_spec inverse buf[k.val]! hinv hpre
    obtain ⟨b, eb, hb, e0, e1⟩ := rust_conditional_select_spec r FieldElement.ZERO c hr rust_zero_valid
    obtain ⟨inverse', ei, hii, ni⟩ := rust_mul_spec inverse x hinv hx
    have prod : toField inverse * (prefixProduct original k.val *
        nonzeroValue original.val[k.val]!) = 1 := by
      change toField inverse * prefixProduct original (k.val+1) = 1
      rw [hk']
      exact einv
    have nextInv : toField inverse' * prefixProduct original k.val = 1 := by
      rw [ni, nx]
      calc
        _ = toField inverse * (prefixProduct original k.val *
          nonzeroValue original.val[k.val]!) := by
            rw [Semiring.mul_assoc, Lean.Grind.CommSemiring.mul_comm (nonzeroValue _)]
        _ = 1 := prod
    have output : IsInverse original.val[k.val]! b := by
      refine ⟨hb, ?_⟩
      by_cases nz : toField original.val[k.val]! = 0
      · rw [e1 (ec.trans (ite_eq_left nz)), nz, Curve448Math.PrimeP.inv_zero, rust_zero_field]
      · rw [e0 (ec.trans (ite_eq_right nz))]
        have eq : toField original.val[k.val]! * toField r = 1 := by
          rw [nr, epre]
          rw [nonzeroValue, ite_eq_right nz] at prod
          calc
            _ = toField inverse * (prefixProduct original k.val *
              toField original.val[k.val]!) := by
                rw [Lean.Grind.CommSemiring.mul_comm (toField original.val[k.val]!), Semiring.mul_assoc]
            _ = 1 := prod
        exact (cancel nz).mp (eq.trans (Curve448Math.PrimeP.inv_mul nz).symm)
    let chunk' := chunk.set k b
    have len' : chunk'.val.length = original.val.length := by
      simp only [chunk', Slice.set_val_eq, List.length_set, hlen]
    have changed (j : Nat) :
        chunk'.val[j]! = if j = k.val then b else chunk.val[j]! := by
      exact Slice.getElem!_Nat_setAtNat chunk k.val j b hkc
    obtain ⟨out, eo, lo, so⟩ := batch_suffix oneEl hone eone original hv hcap buf hm
      chunk' len' k (by omega) inverse' hii nextInv
      (by intro j hj; rw [changed, ite_eq_right (by omega)]; exact head _ (by omega))
      (by
        intro j hj hjo
        rw [changed]
        split
        · rename_i eq
          simpa only [eq] using output
        · exact tail _ (by omega) hjo)
    refine ⟨out, ?_, lo, so⟩
    unfold FieldElement.batch_invert_loop0_loop1 at eo ⊢
    apply loop_next (y := (chunk', k, inverse')) _ eo
    have update : Slice.update chunk k b = ok chunk' := by
      simp only [Slice.update, List.getElem?_eq_getElem hkc]
      rfl
    have index : k.val < (64#usize).val := by change k.val < 64; omega
    simp only [FieldElement.batch_invert_loop0_loop1.body, show i > 0#usize from h,
      ite_true, ek, read, ez, ex, bind_ok, index_ok buf k index, rust_mul_trait,
      er, eb, update, FieldElement.Insts.CoreOpsArithMulAssignFieldElement.mul_assign, ei]
  · have hz : i = 0#usize := UScalar.eq_of_val_eq (by change i.val = 0; omega)
    refine ⟨chunk, ?_, hlen, fun j hj => tail j (by omega) hj⟩
    unfold FieldElement.batch_invert_loop0_loop1
    apply loop_last
    simp [FieldElement.batch_invert_loop0_loop1.body, hz]
termination_by i.val
decreasing_by change i.val - 1 < i.val; omega

private theorem batch_chunk (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (chunk : Slice FieldElement) (hv : ∀ j < chunk.val.length, ValidRust chunk.val[j]!)
    (len : Usize) (hlen : len.val = chunk.val.length) (hcap : len.val ≤ 64)
    (buf : Array FieldElement 64#usize) :
    ∃ buf' product inverse out,
      FieldElement.batch_invert_loop0_loop0 oneEl buf len chunk oneEl 0#usize =
        ok (buf', product, len) ∧ FieldElement.invert product = ok inverse ∧
      FieldElement.batch_invert_loop0_loop1 oneEl buf' chunk len inverse = ok out ∧
      out.val.length = chunk.val.length ∧
      ∀ j < chunk.val.length, IsInverse chunk.val[j]! out.val[j]! := by
  obtain ⟨buf', product, ef, hp, ep, hm⟩ := batch_prefixes oneEl hone eone chunk hv
    len hlen hcap buf 0#usize (Nat.zero_le _) oneEl hone eone
    (fun j hj => (Nat.not_lt_zero j hj).elim)
  obtain ⟨inverse, ei, hi, _, einv, _⟩ := rust_invert_spec product hp
  have enz : toField product ≠ 0 := fun h => prefixProduct_ne chunk len.val (ep.symm.trans h)
  have eq : toField inverse * prefixProduct chunk len.val = 1 := by
    rw [← ep, Lean.Grind.CommSemiring.mul_comm]
    exact einv enz
  obtain ⟨out, eo, hlen', ho⟩ := batch_suffix oneEl hone eone chunk hv
    (by omega) buf' (hlen ▸ hm) chunk rfl len (by omega) inverse hi eq
    (fun _ _ => rfl) (fun j hj hlt => by omega)
  exact ⟨buf', product, inverse, out, ef, ei, eo, hlen', ho⟩


private theorem split_success {α : Type} {m : Result α} {P : α → Prop}
    (h : WP.spec m P) : ∃ r, m = ok r ∧ P r := by
  cases m <;> simp_all

private theorem batch_loop (oneEl : FieldElement)
    (hone : ValidRust oneEl) (eone : toField oneEl = 1)
    (back : Slice FieldElement → Slice FieldElement)
    (inputs : Slice FieldElement) (hv : ∀ j < inputs.val.length, ValidRust inputs.val[j]!)
    (buf : Array FieldElement 64#usize) :
    ∃ buf' out, FieldElement.batch_invert_loop0 oneEl back inputs buf = ok (buf', back out) ∧
      out.val.length = inputs.val.length ∧
      ∀ j < inputs.val.length, IsInverse inputs.val[j]! out.val[j]! := by
  by_cases h : inputs.val.length = 0
  · refine ⟨buf, inputs, ?_, rfl, fun j hj => (Nat.not_lt_zero j (h ▸ hj)).elim⟩
    unfold FieldElement.batch_invert_loop0
    apply loop_last
    simp [FieldElement.batch_invert_loop0.body, core.slice.Slice.is_empty, h]
  · let n := core.cmp.impls.OrdUsize.min (Slice.len inputs) (Slice.len buf.to_slice)
    have hn : n.val = min inputs.val.length 64 := by
      simp [n, core.cmp.impls.OrdUsize.min_val]
    have hle : n.val ≤ inputs.val.length := by rw [hn]; exact Nat.min_le_left ..
    have hcap : n.val ≤ 64 := by rw [hn]; exact Nat.min_le_right ..
    have hnpos : 0 < n.val := by rw [hn]; exact Nat.lt_min.mpr ⟨Nat.pos_of_ne_zero h, by decide⟩
    obtain ⟨⟨⟨chunk, rest⟩, merge⟩, es, scl, srl, scv, srv, sm⟩ :=
      split_success (core.slice.Slice.split_at_mut.spec inputs n hle)
    change chunk.val.length = n.val at scl
    change rest.val.length = inputs.val.length - n.val at srl
    change chunk.val = inputs.val.take n.val at scv
    change rest.val = inputs.val.drop n.val at srv
    have cv (i : Nat) (hi : i < chunk.val.length) :
        chunk.val[i]! = inputs.val[i]! := by
      have hs : i < inputs.val.length := by omega
      have ht : i < (inputs.val.take n.val).length := scv ▸ hi
      simp only [scv, getElem!_pos (inputs.val.take n.val) i ht, getElem!_pos inputs.val i hs,
        List.getElem_take]
    have rv (i : Nat) (hi : i < rest.val.length) :
        rest.val[i]! = inputs.val[n.val + i]! := by
      have hs : n.val + i < inputs.val.length := by omega
      have ht : i < (inputs.val.drop n.val).length := srv ▸ hi
      simp only [srv, getElem!_pos (inputs.val.drop n.val) i ht,
        getElem!_pos inputs.val (n.val+i) hs, List.getElem_drop]
    obtain ⟨buf₁, product, inverse, chunk', ef, ei, ec, lc, hc⟩ :=
      batch_chunk oneEl hone eone chunk (fun i hi => cv i hi ▸ hv i (by omega))
        n scl.symm hcap buf
    let back' (s : Slice FieldElement) := back (merge (chunk', s))
    have shorter : rest.val.length < inputs.val.length := by omega
    obtain ⟨buf₂, rest', er, lr, hr⟩ := batch_loop oneEl hone eone back' rest
      (fun i hi => rv i hi ▸ hv _ (by omega)) buf₁
    let out := merge (chunk', rest')
    obtain ⟨out_val, out_len⟩ := sm chunk' rest' (lc.trans scl) (lr.trans srl)
    refine ⟨buf₂, out, ?_, out_len, ?_⟩
    · unfold FieldElement.batch_invert_loop0 at er ⊢
      apply loop_next (y := (back', rest, buf₁)) _ er
      simp only [FieldElement.batch_invert_loop0.body, core.slice.Slice.is_empty,
        show inputs.length ≠ 0 from h, decide_false, lift, bind_ok, Bool.false_eq_true,
        ite_false, ← show n = core.cmp.impls.OrdUsize.min (Slice.len inputs)
          (Slice.len buf.to_slice) from rfl, es]
      change (do
        let (prefixes, product, i) ←
          FieldElement.batch_invert_loop0_loop0 oneEl buf n chunk oneEl 0#usize
        let inverse ← FieldElement.invert product
        let chunk' ← FieldElement.batch_invert_loop0_loop1 oneEl prefixes chunk i inverse
        ok (cont (fun s => back (merge (chunk', s)), rest, prefixes))) = _
      simp only [ef, bind_tc_ok, ei, ec, back']
    · intro i hi
      by_cases il : i < n.val
      · have ic : i < chunk.val.length := by omega
        have ic' : i < chunk'.val.length := by omega
        rw [← cv i ic]
        have append_lt : i < (chunk'.val ++ rest'.val).length := by
          rw [List.length_append]
          omega
        simpa only [show out.val = chunk'.val ++ rest'.val from out_val,
          getElem!_pos (chunk'.val ++ rest'.val) i append_lt, List.getElem_append_left ic',
          getElem!_pos chunk'.val i ic'] using hc i ic
      · let j := i - n.val
        have ij : n.val + j = i := by dsimp [j]; omega
        have jr : j < rest.val.length := by dsimp [j]; omega
        have jr' : j < rest'.val.length := by omega
        rw [← ij, ← rv j jr]
        have append_lt : n.val+j < (chunk'.val ++ rest'.val).length := by
          rw [List.length_append]
          omega
        have after_chunk : chunk'.val.length ≤ n.val+j := by omega
        have ej : n.val + j - chunk'.val.length = j := by omega
        simpa only [show out.val = chunk'.val ++ rest'.val from out_val,
          getElem!_pos (chunk'.val ++ rest'.val) (n.val+j) append_lt,
          List.getElem_append_right after_chunk, ej, getElem!_pos rest'.val j jr'] using hr j jr
termination_by inputs.val.length
decreasing_by exact shorter

theorem rust_batch_invert_spec (inputs : Slice FieldElement)
    (hv : ∀ i < inputs.val.length, ValidRust inputs.val[i]!) :
    ∃ out, FieldElement.batch_invert inputs = ok out ∧ out.val.length = inputs.val.length ∧
      (∀ i < out.val.length, ValidRust out.val[i]!) ∧
      ∀ i < inputs.val.length, toField out.val[i]! = toField inputs.val[i]! ^ (p-2) := by
  obtain ⟨oneEl, eo, ho, no⟩ := rust_one_spec
  obtain ⟨buf, out, er, len, spec⟩ := batch_loop oneEl ho no (fun s => s) inputs hv
    (Array.repeat 64#usize oneEl)
  obtain ⟨_, ez⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
    FieldElement.Insts.ZeroizeZeroize (fun a => by
      obtain ⟨b, eb⟩ := Array.Insts.ZeroizeZeroize.zeroize_succeeds
        (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) a
      exact ⟨b, by simp only [FieldElement.Insts.ZeroizeZeroize.zeroize, eb, bind_ok]⟩) buf
  refine ⟨out, ?_, len, fun i hi => (spec i (len ▸ hi)).1, fun i hi => (spec i hi).2⟩
  simp only [FieldElement.batch_invert, eo, er, bind_ok]
  change Std.bind (Array.Insts.ZeroizeZeroize.zeroize FieldElement.Insts.ZeroizeZeroize buf)
    (fun _ => ok out) = _
  rw [ez, bind_ok]

/-! ### Square-root ratio -/

private theorem equality_choice (x y : F) :
    ((if x = y then 1#u8 else 0#u8) == 1#u8) = (x == y) := by
  by_cases eq : x = y <;> simp [eq]

theorem rust_sqrt_ratio_m1_spec (u v : FieldElement) (hu : ValidRust u) (hv : ValidRust v) :
    ∃ flag r, FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ ValidRust r ∧
      (flag == 1#u8, toField r) = sqrtRatioM1 (toField u) (toField v) ∧
      (flag = 0#u8 ∨ flag = 1#u8) := by
  obtain ⟨uv, euv, huv, luv⟩ := rust_mul_spec u v hu hv
  obtain ⟨q, eq, hq, lq⟩ := rust_pow_p_minus_3_div_4_spec uv huv
  obtain ⟨a, ea, ha, la⟩ := rust_mul_spec u q hu hq
  obtain ⟨s, es, hs, ls⟩ := rust_square_spec a ha
  obtain ⟨check, ec, hc, lc⟩ := rust_mul_spec v s hv hs
  obtain ⟨r, er, hr, lr⟩ := rust_ct_abs_spec a ha
  let flag : U8 := if toField check = toField u then 1#u8 else 0#u8
  refine ⟨flag, r, ?_, hr, ?_, ?_⟩
  · simp only [FieldElement.sqrt_ratio_m1, euv, eq, ea, es, ec, er, rust_ct_eq_spec check u hc hu,
      bind_ok, flag]
  · have evalCheck : toField check =
        toField v * (toField u * (toField u * toField v)^((p-3)/4))^2 := by
      rw [lc, ls, la, lq, luv]
    have evalRoot : toField r =
        Curve448Math.PrimeP.abs (toField u * (toField u * toField v)^((p-3)/4)) := by
      rw [lr, la, lq, luv]
    unfold sqrtRatioM1
    dsimp only
    rw [← evalCheck, ← evalRoot]
    exact congrArg (fun bit => (bit, toField r)) (equality_choice (toField check) (toField u))
  · unfold flag
    split <;> simp

theorem rust_sqrt_ratio_m1_sound (u v : FieldElement) (hu : ValidRust u) (hv : ValidRust v) :
    ∃ flag r, FieldElement.sqrt_ratio_m1 u v = ok (flag, r) ∧ ValidRust r ∧
      (flag = 1#u8 ↔ ∃ x : F, toField v*x^2 = toField u) ∧
      (flag = 1#u8 → toField v*(toField r)^2 = toField u) ∧
      (flag = 0#u8 → toField v ≠ 0 → toField v*(toField r)^2 = -toField u) ∧
      isNeg (toField r) = false ∧
      (toField u = 0 → flag = 1#u8 ∧ toField r = 0) ∧
      (toField v = 0 → toField u ≠ 0 → flag = 0#u8 ∧ toField r = 0) := by
  obtain ⟨flag, r, er, hr, eq, hbit⟩ := rust_sqrt_ratio_m1_spec u v hu hv
  have spec := sqrtRatioM1_spec (toField u) (toField v)
  rw [← eq] at spec
  have false_iff : (flag == 1#u8) = false ↔ flag = 0#u8 := by
    rcases hbit with rfl | rfl <;> decide
  exact ⟨flag, r, er, hr, by simpa only [beq_iff_eq, false_iff] using spec⟩

end Curve448Core.FieldCompleteProofs
