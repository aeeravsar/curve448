module
public import Aeneas
public import Curve448Core.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

open curve448

/-- The extraction uses the release semantics of `Choice::from`. -/
def subtle.Choice.Insts.CoreConvertFromU8.from (b : Std.U8) : Result subtle.Choice :=
  ok b

def subtle.Choice.unwrap_u8 (choice : subtle.Choice) : Result Std.U8 :=
  ok choice

def Bool.Insts.CoreConvertFromChoice.from (choice : subtle.Choice) : Result Bool :=
  ok (choice != 0#u8)

def subtle.Choice.Insts.CoreOpsBitBitAndChoiceChoice.bitand
    (a b : subtle.Choice) : Result subtle.Choice :=
  ok (a &&& b)

def subtle.Choice.Insts.CoreOpsBitBitOrChoiceChoice.bitor
    (a b : subtle.Choice) : Result subtle.Choice :=
  ok (a ||| b)

def subtle.Choice.Insts.CoreOpsBitNotChoice.not (choice : subtle.Choice) : Result subtle.Choice :=
  ok (1#u8 ^^^ (choice &&& 1#u8))

def U8.Insts.SubtleConstantTimeEq.ct_eq (a b : Std.U8) : Result subtle.Choice :=
  ok (if a == b then 1#u8 else 0#u8)

def U64.Insts.SubtleConstantTimeEq.ct_eq (a b : Std.U64) : Result subtle.Choice :=
  ok (if a == b then 1#u8 else 0#u8)

/-- The slice comparison checks lengths before accumulating every element's flag. -/
def Slice.Insts.SubtleConstantTimeEq.ct_eq
    {T : Type _} (eqInst : subtle.ConstantTimeEq T) (a b : Slice T) : Result subtle.Choice :=
  if a.val.length != b.val.length then ok 0#u8
  else
    (a.val.zip b.val).foldlM (fun flag (x, y) => do
      let equal ← eqInst.ct_eq x y
      ok (flag &&& equal)) 1#u8

def U8.Insts.SubtleConditionallySelectable.conditional_select
    (a b : Std.U8) (choice : subtle.Choice) : Result Std.U8 :=
  let mask := U8.wrapping_sub 0#u8 choice
  ok (a ^^^ (mask &&& (a ^^^ b)))

def U64.Insts.SubtleConditionallySelectable.conditional_select
    (a b : Std.U64) (choice : subtle.Choice) : Result Std.U64 :=
  if choice == 1#u8 then ok b
  else if choice == 0#u8 then ok a
  else
    let mask := U64.wrapping_sub 0#u64 (core.convert.num.FromU64U8.from choice)
    ok (a ^^^ (mask &&& (a ^^^ b)))

@[trait_default]
def subtle.ConditionallySelectable.conditional_assign.default
    {T : Type _} (selectInst : subtle.ConditionallySelectable T)
    (a b : T) (choice : subtle.Choice) : Result T :=
  selectInst.conditional_select a b choice

@[trait_default]
def subtle.ConditionallySelectable.conditional_swap.default
    {T : Type _} (selectInst : subtle.ConditionallySelectable T)
    (a b : T) (choice : subtle.Choice) : Result (T × T) := do
  let a' ← selectInst.conditional_assign a b choice
  let b' ← selectInst.conditional_assign b a choice
  ok (a', b')

def subtle.CtOption.new {T : Type _} (value : T) (choice : subtle.Choice) :
    Result (subtle.CtOption T) :=
  ok ⟨value, choice⟩

def subtle.CtOption.is_some {T : Type _} (x : subtle.CtOption T) : Result subtle.Choice :=
  ok x.flag

def subtle.CtOption.unwrap_or {T : Type _} (selectInst : subtle.ConditionallySelectable T)
    (x : subtle.CtOption T) (fallback : T) : Result T :=
  selectInst.conditional_select fallback x.value x.flag

def core.option.Option.Insts.CoreConvertFromCtOption.from
    {T : Type _} (x : subtle.CtOption T) : Result (Option T) :=
  ok (if x.flag == 1#u8 then some x.value else none)

/-- The volatile write replaces the value by its Rust default. -/
def zeroize.Zeroize.Blanket.zeroize
    {Z : Type _} (defaultInst : zeroize.DefaultIsZeroes Z) (_ : Z) : Result Z :=
  defaultInst.coredefaultDefaultInst.default

set_option linter.style.nameCheck false in
/-- The `ZeroizeOnDrop` derive dispatches to `Zeroize::zeroize` for each field. -/
def zeroize.__internal.AssertZeroize.Blanket.zeroize_or_on_drop
    {Z : Type _} (zeroizeInst : zeroize.Zeroize Z) (x : Z) : Result Z :=
  zeroizeInst.zeroize x

def zeroize.Zeroize.arrayElements {Z : Type _} (zeroizeInst : zeroize.Zeroize Z) :
    {n : Nat} → Aeneas.Data.ListN.ListN Z n → Result (Aeneas.Data.ListN.ListN Z n)
  | _, .nil => ok .nil
  | _, .cons x xs => do
    let x ← zeroizeInst.zeroize x
    let xs ← zeroize.Zeroize.arrayElements zeroizeInst xs
    ok (.cons x xs)

/-- Array zeroization invokes the element's implementation in order. -/
def Array.Insts.ZeroizeZeroize.zeroize
    {Z : Type _} {N : Std.Usize} (zeroizeInst : zeroize.Zeroize Z) (x : Array Z N) :
    Result (Array Z N) := do
  let cells ← zeroize.Zeroize.arrayElements zeroizeInst x.list
  ok ⟨cells⟩

theorem Array.Insts.ZeroizeZeroize.zeroize_succeeds
    {Z : Type _} {N : Std.Usize} (zeroizeInst : zeroize.Zeroize Z)
    (h : ∀ x, ∃ y, zeroizeInst.zeroize x = ok y) (a : Array Z N) :
    ∃ b, Array.Insts.ZeroizeZeroize.zeroize zeroizeInst a = ok b := by
  have go {n : Nat} (xs : Aeneas.Data.ListN.ListN Z n) :
      ∃ ys, zeroize.Zeroize.arrayElements zeroizeInst xs = ok ys := by
    induction xs with
    | nil => exact ⟨.nil, rfl⟩
    | cons x xs ih =>
      obtain ⟨y, hy⟩ := h x
      obtain ⟨ys, hys⟩ := ih
      exact ⟨.cons y ys, by simp only [zeroize.Zeroize.arrayElements, hy, hys, bind_ok]⟩
  obtain ⟨cells, hc⟩ := go a.list
  exact ⟨⟨cells⟩, by simp only [Array.Insts.ZeroizeZeroize.zeroize, hc, bind_ok]⟩

def zeroize.Zeroizing.new {Z : Type _} (_ : zeroize.Zeroize Z) (x : Z) :
    Result (zeroize.Zeroizing Z) :=
  ok ⟨x⟩

def zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref {Z : Type _} (_ : zeroize.Zeroize Z)
    (x : zeroize.Zeroizing Z) : Result Z :=
  ok x.value

def zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut {Z : Type _} (_ : zeroize.Zeroize Z)
    (x : zeroize.Zeroizing Z) : Result (Z × (Z → zeroize.Zeroizing Z)) :=
  ok (x.value, zeroize.Zeroizing.mk)
