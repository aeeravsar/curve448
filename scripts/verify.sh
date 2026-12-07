#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
if [[ -d "$HOME/.elan/bin" ]]; then
    export PATH="$HOME/.elan/bin:$PATH"
fi

echo "==> Checking rustdoc (warnings as errors)"
RUSTDOCFLAGS="-D warnings" cargo doc --locked --no-deps

echo "==> Running clippy (warnings as errors)"
cargo clippy --locked --all-targets -- -D warnings

echo "==> Building standalone Lean 4 mathematical proofs"
(cd verification/math && lake --wfail build)

echo "==> Checking standalone Lean 4 proofs for sorry / admit / native_decide / custom axioms"
if grep -rnE '\b(sorry|admit|native_decide|run_cmd|mkPrivateNameCore)\b' verification/math/Curve448Math/ verification/math/Curve448Math.lean; then
    echo "ERROR: found forbidden proof shortcut in Lean proofs" >&2
    exit 1
fi
(cd verification/math && lake env lean --stdin <<'LEAN'
import Lean
import Curve448Math
import Curve448Math.PrimeP
import Curve448Math.PrimeQ
import Curve448Math.Montgomery
import Curve448Math.Edwards
import Curve448Math.Decaf
import Curve448Math.Shake256

#eval show Lean.Elab.Command.CommandElabM Unit from do
  let allowed : List Lean.Name := [`propext, `Classical.choice, `Quot.sound]
  let env ← Lean.getEnv
  let mut checked : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]!
    if m.getRoot == `Curve448Math then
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
  if checked < 100 then
    throwError "unexpectedly low public theorem count: {checked}"
  Lean.logInfo m!"Verified all {checked} public theorems in Curve448Math use only standard Lean axioms."
LEAN
)

echo "==> Running Rust tests and conformance suite"
cargo test --locked

echo "==> All checks passed."
