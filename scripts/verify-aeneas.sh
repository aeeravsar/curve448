#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

require_extraction=0
for arg in "$@"; do
    case "$arg" in
        --require-extraction) require_extraction=1 ;;
        -h|--help)
            echo "Usage: $0 [--require-extraction]"
            echo "  --require-extraction  Fail if charon/aeneas are not available to re-extract Rust MIR."
            exit 0
            ;;
        *)
            echo "Unknown option: $arg" >&2
            exit 2
            ;;
    esac
done

if [[ -d "$HOME/.elan/bin" ]]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi
if [[ -n "${AENEAS_BIN:-}" ]]; then
    export PATH="$AENEAS_BIN:$PATH"
fi

if [[ -n "${AENEAS_LEAN_DIR:-}" ]]; then
    if [[ ! -d "$AENEAS_LEAN_DIR" ]]; then
        echo "ERROR: AENEAS_LEAN_DIR not found: $AENEAS_LEAN_DIR" >&2
        exit 1
    fi
    export AENEAS_LEAN_DIR
elif command -v aeneas >/dev/null 2>&1; then
    aeneas_bin="$(command -v aeneas)"
    aeneas_dir="$(dirname -- "$(readlink -f "$aeneas_bin" 2>/dev/null || printf '%s' "$aeneas_bin")")"
    if [[ -f "$aeneas_dir/backends/lean/lakefile.lean" ]]; then
        export AENEAS_LEAN_DIR="$aeneas_dir/backends/lean"
    fi
fi

if [[ -n "${AENEAS_LEAN_DIR:-}" && ! -e verification/proofs/.lake/packages && -d "$AENEAS_LEAN_DIR/.lake/packages" ]]; then
    mkdir -p verification/proofs/.lake
    ln -s "$AENEAS_LEAN_DIR/.lake/packages" verification/proofs/.lake/packages
fi

if command -v charon >/dev/null 2>&1 && command -v aeneas >/dev/null 2>&1; then
    echo "==> Verifying committed Lean MIR matches fresh Rust extraction"
    ./scripts/extract-aeneas.sh --check
elif [[ "$require_extraction" -eq 1 ]]; then
    echo "ERROR: --require-extraction set, but charon/aeneas were not found on PATH (or AENEAS_BIN)" >&2
    exit 1
else
    echo "==> WARNING: charon/aeneas not installed; skipping fresh Rust-to-Lean MIR drift check (committed Types.lean and Funs.lean were NOT re-extracted)"
fi

echo "==> Checking Lean proofs for forbidden shortcuts"
if grep -rnE '\b(sorry|admit|native_decide|run_cmd|mkPrivateNameCore)\b' verification/proofs/Curve448Core/ verification/math/Curve448Math/ verification/math/Curve448Math.lean; then
    echo "ERROR: found forbidden proof shortcut in Aeneas proofs" >&2
    exit 1
fi

echo "==> Building all Aeneas Rust MIR refinement proofs and SoundnessContract"
(
  cd verification/proofs
  if [[ ! -f .lake/packages/mathlib/.lake/build/lib/lean/Mathlib.olean ]]; then
    lake exe cache get
  fi
  lake --wfail build Curve448Core.SoundnessContract
)

echo "==> Auditing axiom declarations and public theorem dependencies in Curve448Math and Curve448Core"
(cd verification/proofs && lake env lean --stdin <<'LEAN'
import Lean
import Curve448Core.SoundnessContract

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `Curve448Math || m.getRoot == `Curve448Core then
      let modData := env.header.moduleData[i]!
      for c in modData.constNames do
        if let some (.axiomInfo _) := env.find? c then
          throwError "unexpected axiom declaration {c}"
        if !Lean.isPrivateName c then
          if let some (.thmInfo _) := env.find? c then
            let axioms ← Lean.collectAxioms c
            for ax in axioms do
              if !allowed.contains ax then
                throwError "non-standard axiom {ax} in {c}"
            checked := checked + 1
  if checked < 500 then
    throwError "unexpectedly low public theorem count: {checked}"
  Lean.logInfo m!"Verified all {checked} public theorems across Curve448Math and Curve448Core use only standard Lean axioms."
LEAN
)

echo "==> All Aeneas Rust MIR checks passed."
