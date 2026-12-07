#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."

skip_ctgrind=0
for arg in "$@"; do
    case "$arg" in
        --skip-ctgrind) skip_ctgrind=1 ;;
        -h|--help)
            echo "Usage: $0 [--skip-ctgrind]"
            echo "  --skip-ctgrind  Skip the Valgrind Memcheck taint audit."
            exit 0
            ;;
        *)
            echo "Unknown option: $arg" >&2
            exit 2
            ;;
    esac
done

echo "================================================================"
echo "Step 1/4: Rust lints, standalone Lean 4 proofs, RFC & OpenSSL tests"
echo "================================================================"
./scripts/verify.sh

echo "================================================================"
echo "Step 2/4: Fresh Rust MIR extraction check, Aeneas proofs & SoundnessContract"
echo "================================================================"
./scripts/verify-aeneas.sh --require-extraction

echo "================================================================"
echo "Step 3/4: x86-64 release constant-time disassembly audit"
echo "================================================================"
./scripts/audit-ct.sh

if [[ "$skip_ctgrind" -eq 0 ]]; then
    echo "================================================================"
    echo "Step 4/4: Valgrind Memcheck constant-time taint audit (ctgrind)"
    echo "================================================================"
    ./scripts/audit-ctgrind.sh
    echo "================================================================"
    echo "ALL VERIFICATION GATES PASSED."
    echo "================================================================"
else
    echo "================================================================"
    echo "ENABLED VERIFICATION GATES PASSED. CTGRIND WAS SKIPPED (--skip-ctgrind)."
    echo "================================================================"
fi
