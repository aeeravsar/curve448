# curve448

A `no_std`, zero-`unsafe` Rust implementation of Curve448 (X448, Ed448, Ed448ph, and Decaf448), formally verified in Lean 4 from the Rust source.

- **X448** (RFC 7748): Diffie-Hellman key agreement.
- **Ed448 and Ed448ph** (RFC 8032): digital signatures (standard cofactored and strict cofactorless verification) with an internal FIPS 202 `SHAKE256`.
- **Decaf448** (RFC 9496): prime-order group with canonical 56-byte encodings, hash-to-group, constant-time basepoint multiplication, and variable-time multi-scalar multiplication.

Depends only on `subtle` and `zeroize`.

## Usage

```toml
[dependencies]
curve448 = "0.1"
```

### X448

```rust
use curve448::{MontgomeryPoint, diffie_hellman, x448_base};

let alice_secret = [0x11u8; 56];
let bob_secret = [0x22u8; 56];

let alice_public = MontgomeryPoint(x448_base(&alice_secret));
let bob_public = MontgomeryPoint(x448_base(&bob_secret));

let alice_shared = diffie_hellman(&alice_secret, &bob_public).unwrap();
let bob_shared = diffie_hellman(&bob_secret, &alice_public).unwrap();
assert_eq!(alice_shared, bob_shared);
```

### Ed448

```rust
use curve448::ed448::SigningKey;

let signing_key = SigningKey::from_bytes(&[0x33u8; 57]);
let verifying_key = signing_key.verifying_key();

let signature = signing_key.sign(b"hello curve448");
assert!(verifying_key.verify_strict(b"hello curve448", &signature).is_ok());
```

### Decaf448

```rust
use curve448::{DecafPoint, Scalar};

let point = DecafPoint::from_uniform_bytes(&[0x42u8; 112]);
let scalar = Scalar::from_u64(7);

let encoded = (point * scalar).compress();
let decoded = encoded.decompress().unwrap();
assert_eq!(decoded, point * scalar);
```

### API Safety Notes

- Use `diffie_hellman` instead of raw `x448` so all-zero shared secrets from low-order peer keys are rejected in constant time.
- Use `VerifyingKey::verify_strict` when empty-context Ed448 protocols need cofactorless verification and rejection of identity, small-order, and mixed-order public keys.
- Use `DecafPoint` instead of `EdwardsPoint` for protocols that assume a prime-order group with non-malleable encodings.
- Call `vartime_*` helpers (`vartime_double_scalar_mul_basepoint`, `vartime_multiscalar_mul`) only on public scalars and points. For secret scalars, use `mul_base` or `mul_scalar`.
- Ed448 verification runs in variable time with respect to the public transcript; key derivation and signing run in constant time.

## Verification

Charon and Aeneas translate every cryptographic operation in `src/` from Rust MIR into Lean 4, and the Lean 4 kernel checks their correctness proofs. The extraction list in `scripts/extract-aeneas.sh` excludes standard Rust trait and formatting glue such as `Debug`, `Sum`, and operator forwarding. The proofs are paired with RFC 7748, RFC 8032, RFC 9496, and NIST FIPS 202 test vectors, differential tests against OpenSSL, x86-64 release disassembly checks, and Valgrind Memcheck taint analysis.

GitHub Actions runs every check on pushes to `main`, pushes of `v*` tags, and pull requests. This includes fresh Rust MIR extraction with a pinned upstream Aeneas release. Run the full suite from a repository checkout.

```sh
./scripts/verify-all.sh
```

See [VERIFICATION.md](VERIFICATION.md) for the skeptic's audit walkthrough, prerequisites, and Trusted Computing Base.

## Repository Layout

- `src/`: library implementation (`field`, `scalar`, `montgomery`, `edwards`, `decaf`, `shake256`, `ed448`).
- `tests/`: RFC 7748, RFC 8032, and RFC 9496 test vectors and differential tests against OpenSSL.
- `verification/math`: standalone Lean 4 mathematical foundations (`PrimeP`, `PrimeQ`, `Montgomery`, `Edwards`, `Decaf`, `Shake256`) with zero external Lean dependencies.
- `verification/proofs`: Charon/Aeneas Rust MIR translation (`Types.lean`, `Funs.lean`), external `subtle`/`zeroize` models, refinement proofs, and [SoundnessContract.lean](verification/proofs/Curve448Core/SoundnessContract.lean).
- `scripts/`: verification and constant-time audit scripts.

## Security and License

This library has not undergone a third-party cryptographic audit. Constant-time codegen depends on compiler version and CPU target; re-run `./scripts/audit-ct.sh` and `./scripts/audit-ctgrind.sh` when changing toolchains or targets. Report suspected vulnerabilities privately before opening a public issue.

Released into the public domain under the [Unlicense](UNLICENSE).
