# Verifying curve448 From Scratch

The Lean 4 kernel checks the proofs. The verification scripts reject `sorry`, `admit`, `native_decide`, `run_cmd`, and `mkPrivateNameCore` in the proof sources. The axiom audit rejects every `.axiomInfo` declaration in `Curve448Math` and `Curve448Core`. It also checks that the transitive axiom dependencies of every public theorem in those modules are limited to `propext`, `Classical.choice`, and `Quot.sound`.

## 1. What to Read

Inspect these four places to audit the full specification and Rust-to-Lean boundary:

1. [SoundnessContract.lean](verification/proofs/Curve448Core/SoundnessContract.lean): defines `p`, `q`, `leBytes`, `fieldVal`, `scalarVal`, `onEdwardsCurve`, `edwardsEq`, `decafEq`, and `validDecaf` in elementary arithmetic, then states correctness theorems for the cryptographic operations listed in `scripts/extract-aeneas.sh`, using the Aeneas translations in `verification/proofs/Curve448Core/Funs.lean`.
2. [Shake256.lean](verification/math/Curve448Math/Shake256.lean): standalone FIPS 202 `SHAKE256` specification (`theta`, `rho`, `pi`, `chi`, `iota`, `rate = 136`, domain suffix `0x1f`, padding), with kernel-checked Algorithm 5 LFSR round constants and NIST test vectors.
3. [TypesExternal.lean](verification/proofs/Curve448Core/TypesExternal.lean) and [FunsExternal.lean](verification/proofs/Curve448Core/FunsExternal.lean): value-level Lean models for the extracted calls into `subtle` and `zeroize`. They use release `Choice::from` semantics. Automatic `Drop` of `Zeroizing` locals and debug assertions are outside the MIR model; `Shake256::drop` is modeled and proved.
4. [extract-aeneas.sh](scripts/extract-aeneas.sh) and [verify-aeneas.sh](scripts/verify-aeneas.sh): confirm that `extract-aeneas.sh --check` re-extracts Lean MIR from `src/` with `-warnings-as-errors`, rejects any unmodeled external axioms, and fails on any byte difference against committed `Types.lean` or `Funs.lean`.

## 2. Running the Checks

```sh
./scripts/verify-all.sh
```

`verify-all.sh` passes `--require-extraction` to `verify-aeneas.sh` and requires fresh Rust MIR extraction. Pass `--skip-ctgrind` if Valgrind is not installed.

### Prerequisites

- Rust toolchain with `clippy` and `rustdoc` (MSRV 1.85 in `Cargo.toml`).
- Lean 4 via Elan (toolchain pinned in `verification/math/lean-toolchain` and `verification/proofs/lean-toolchain`). `verification/math/` has zero external Lean dependencies; `verification/proofs/` depends on Aeneas's Lean standard library (`AeneasVerif/aeneas.git @ 7d2dc39`), which transitively uses Mathlib (fetched automatically via `lake exe cache get`).
- System OpenSSL 3.x CLI supporting X448 and Ed448.
- GNU `objdump` (x86-64) for `audit-ct.sh` and Python 3 for both constant-time audits.
- Linux `valgrind`, `gcc`, and `/usr/include/valgrind/memcheck.h` for `audit-ctgrind.sh`.
- For fresh MIR extraction, unpack the pinned upstream `AeneasVerif/aeneas` release (`nightly-2026.12.06-7d2dc39`), put its directory on `PATH` (or set `AENEAS_BIN`), and install the Rust nightly listed in its `rust-toolchain` with `--component rustc-dev`. When run directly without `--require-extraction`, `verify-aeneas.sh` can check the Lean proofs and axioms using committed MIR if Charon or Aeneas is unavailable.

GitHub Actions ([ci.yml](.github/workflows/ci.yml)) runs all stages on pushes to `main`, pushes of `v*` tags, and pull requests: `verify.sh`, Rust 1.85 MSRV tests, `audit-ct.sh`, `audit-ctgrind.sh`, and `verify-aeneas.sh --require-extraction` using the SHA256-verified upstream Aeneas release.

### What Each Script Checks

- `scripts/verify.sh`: runs rustdoc and Clippy with warnings as errors (`--locked`), builds the standalone Lean proofs in `verification/math/` (including kernel-checked primality of `p` and `q`), audits axiom declarations and public theorem dependencies in `Curve448Math`, and runs the RFC, NIST, and OpenSSL test suite.
- `scripts/verify-aeneas.sh`: checks for Rust MIR drift with `extract-aeneas.sh --check`, scans for forbidden proof shortcuts, builds `Curve448Core.SoundnessContract` with `lake --wfail`, and audits axiom declarations and public theorem dependencies in `Curve448Math` and `Curve448Core`.
- `scripts/audit-ct.sh`: inspects x86-64 release disassembly for zero `div` or `idiv` instructions in audited constant-time symbols and zero conditional jumps in branchless functions. For functions with fixed public loops or public length or index checks, `scripts/audit-ctgrind.sh` verifies branch secret-independence via Valgrind Memcheck.
- `scripts/audit-ctgrind.sh`: builds a `no_std` release staticlib harness, taints secret inputs via Valgrind Memcheck across three distinct inputs, and requires 0 Valgrind errors across field, scalar, X448, Edwards, Ed448 signing, and Decaf448.

## 3. Trusted Computing Base

Even with a green `./scripts/verify-all.sh` run, these components sit outside the Lean 4 proof:

1. **Tooling and standard library models:** the Lean 4 kernel, `rustc` and LLVM, Charon and Aeneas, Aeneas's Rust standard library models, and the upstream Mathlib and Aeneas `.olean` caches.
2. **External crate models and binary `Choice`:** `subtle` and `zeroize` models in `TypesExternal.lean` and `FunsExternal.lean`. Conditional selection assumes `subtle`'s documented `0`/`1` `Choice` invariant; all internal `Choice::from` sites are verified binary, while `rust_scalar_conditional_select_noncanonical` documents that passing an out-of-contract `Choice::from(2)` in release mode can violate scalar canonicality.
3. **Volatile memory erasure:** Lean zeroization theorems prove properties of returned values, not compiler-emitted volatile stores, register spills, or stack copies. `audit-ct.sh` confirms `drop_glue`/`drop_in_place` for `Shake256`, `zeroize`, and in-place `finalize_into` are emitted in the compiled binary, subject to standard Rust/LLVM volatile-write semantics.
4. **Total curve order `|E(F_p)| = 4q`:** primality of `p` and `q` and `[q]B = O` / `[q]G = O` are proved inside Lean; the total Edwards448 group order `|E(F_p)| = 4q` is an external standard mathematical fact.
5. **Hardware timing:** Lean proves functional correctness and panic-freedom, not hardware timing. Constant-time codegen is checked on x86-64 release binaries by `audit-ct.sh` and `audit-ctgrind.sh`.
