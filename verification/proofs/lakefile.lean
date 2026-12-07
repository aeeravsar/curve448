import Lake
open Lake DSL

package «curve448_aeneas» where
  leanOptions := #[⟨`weak.linter.dupNamespace, false⟩]

require curve448_math from "../math"

-- Optionally set AENEAS_LEAN_DIR to a local Aeneas Lean backend directory
-- (such as an unpacked Aeneas release's backends/lean) to reuse cached oleans.
meta if (run_io IO.getEnv "AENEAS_LEAN_DIR").isSome then
  require aeneas from (run_io do
    match ← IO.getEnv "AENEAS_LEAN_DIR" with
    | some p => return System.FilePath.mk p
    | none => return System.FilePath.mk ".")
else
  require aeneas from git
    "https://github.com/AeneasVerif/aeneas.git" @ "7d2dc39" / "backends/lean"

@[default_target]
lean_lib «Curve448Core» {}
