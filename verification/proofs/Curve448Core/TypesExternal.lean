module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-- Model of `subtle::Choice` (an 8-bit `0` or `1` flag). -/
@[reducible]
def subtle.Choice := Std.U8

/-- A constant-time option retains its payload even when the flag is zero. -/
structure subtle.CtOption (T : Type _) where
  value : T
  flag : subtle.Choice

/-- The value stored in a `Zeroizing` wrapper. -/
structure zeroize.Zeroizing (Z : Type _) where
  value : Z
