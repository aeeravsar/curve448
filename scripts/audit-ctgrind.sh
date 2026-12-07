#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
trap 'echo "FAIL: ctgrind audit (see output above)." >&2' ERR

if ! command -v valgrind >/dev/null || [[ ! -r /usr/include/valgrind/memcheck.h ]] || ! command -v gcc >/dev/null; then
    echo "FAIL: ctgrind requires Valgrind, /usr/include/valgrind/memcheck.h, and GCC." >&2
    exit 1
fi

mkdir "$tmp/driver"
cat > "$tmp/audit.rs" <<'RUST'
#![no_std]

use core::{hint::black_box, panic::PanicInfo};
use curve448::{
    CompressedDecaf, CompressedEdwardsY, DecafPoint, EdwardsPoint, FieldElement,
    MontgomeryPoint, Scalar, ed448::SigningKey, montgomery,
};
use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};

#[panic_handler]
fn panic(_: &PanicInfo<'_>) -> ! {
    // A panic must fail the audit even if Memcheck found no taint errors.
    unsafe extern "C" {
        fn abort() -> !;
    }
    unsafe { abort() }
}

fn audit_field(a_bytes: &[u8; 56], b_bytes: &[u8; 56], choice: Choice) {
    let a = FieldElement::from_bytes_mod_p(a_bytes);
    let b = FieldElement::from_bytes_mod_p(b_bytes);
    let small = u32::from_le_bytes(*b_bytes.first_chunk().unwrap());
    black_box(FieldElement::from_bytes_canonical(a_bytes));
    black_box(a.add(&b));
    black_box(a.sub(&b));
    black_box(a.neg());
    black_box(a.mul(&b));
    black_box(a.square());
    black_box(a.mul_small(small));
    black_box(a.invert());
    let mut batch = [a; 65];
    batch[1] = b;
    batch[63] = FieldElement::conditional_select(&a, &FieldElement::ZERO, choice);
    batch[64] = b;
    FieldElement::batch_invert(&mut batch);
    black_box(batch);
    black_box(FieldElement::sqrt_ratio_m1(&a, &b));
    black_box(a.ct_abs());
    black_box(a.is_negative());
    black_box(a.ct_eq(&b));
    black_box(FieldElement::conditional_select(&a, &b, choice));
    black_box(a.to_bytes());
}

fn audit_scalar(input: &[u8; 114], bytes: &[u8; 56], choice: Choice) -> Scalar {
    let a = Scalar::from_bytes_mod_order(bytes);
    let b = Scalar::from_bytes_mod_order_wide(input.first_chunk().unwrap());
    black_box(Scalar::from_bytes_mod_order_114(input));
    black_box(Scalar::from_canonical_bytes(bytes));
    black_box(a.add(&b));
    black_box(a.sub(&b));
    black_box(a.neg());
    black_box(a.mul(&b));
    black_box(a.invert());
    black_box(a.bit(173)); // The API takes a public bit index.
    black_box(a.ct_eq(&b));
    black_box(Scalar::conditional_select(&a, &b, choice));
    black_box(a.to_bytes());
    a
}

// C supplies a pointer to a fully initialized 114-byte buffer marked undefined
// in Memcheck. Keep all results, including validity flags, tainted. black_box
// makes the results observable to the optimizer without branching on them.
#[unsafe(no_mangle)]
pub extern "C" fn audit(input: &[u8; 114]) {
    let a = input.first_chunk::<56>().unwrap();
    let b = input.last_chunk::<56>().unwrap();
    let choice = Choice::from(a[0] & 1);
    audit_field(a, b, choice);
    let scalar = audit_scalar(input, a, choice);

    black_box(montgomery::x448(a, b));
    black_box(montgomery::x448_base(a));
    let ss1 = montgomery::diffie_hellman(a, &MontgomeryPoint(*b));
    let ss2 = montgomery::diffie_hellman(b, &MontgomeryPoint(*a));
    let zero_ss = montgomery::SharedSecret::conditional_select(
        &ss1.unwrap_or(montgomery::diffie_hellman(&[1; 56], &MontgomeryPoint(montgomery::X448_BASEPOINT_BYTES)).unwrap()),
        &ss2.unwrap_or(montgomery::diffie_hellman(&[1; 56], &MontgomeryPoint(montgomery::X448_BASEPOINT_BYTES)).unwrap()),
        choice,
    );
    black_box(zero_ss.ct_eq(&zero_ss));
    black_box((ss1, ss2));

    let edwards = EdwardsPoint::mul_base(&scalar);
    let doubled = black_box(edwards.double());
    black_box(edwards.add(&doubled));
    black_box(doubled.mul_scalar(&scalar));
    let compressed = black_box(edwards.compress());
    black_box(compressed.decompress());
    black_box(CompressedEdwardsY(*input.last_chunk().unwrap()).decompress());
    black_box(edwards.is_torsion_free());

    let key = SigningKey::from_bytes(input.first_chunk().unwrap());
    black_box(key.verifying_key());
    black_box(key.sign(b"ctgrind audit"));
    let _ = black_box(key.sign_with_context(b"ctgrind audit", b"ctx"));
    let _ = black_box(key.sign_prehashed(b"ctgrind audit", b"ctx"));

    let decaf = DecafPoint::from_uniform_bytes(input.first_chunk().unwrap());
    black_box(DecafPoint::mul_base(&scalar));
    let doubled = black_box(decaf.double());
    black_box(decaf.add(&doubled));
    black_box(doubled.mul_scalar(&scalar));
    black_box(decaf.ct_eq(&doubled));
    let compressed = black_box(decaf.compress());
    black_box(compressed.decompress());
    black_box(CompressedDecaf(*b).decompress());
}
RUST

cat > "$tmp/driver/main.c" <<'C'
#include <stddef.h>
#include <string.h>
#include <valgrind/memcheck.h>

extern void audit(const unsigned char input[114]);
void rust_eh_personality(void) {}

int main(void) {
    unsigned char input[114];
    for (size_t i = 0; i < sizeof(input); ++i) {
        input[i] = (unsigned char)(17 + 73 * i);
    }
    input[55] &= 0x3f; /* Start with a canonical field element and scalar. */
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);

    memset(input, 0xff, sizeof(input));
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);

    memset(input, 0, sizeof(input));
    VALGRIND_MAKE_MEM_UNDEFINED(input, sizeof(input));
    audit(input);
    return 0;
}
C

# Use the workspace lockfile for curve448 and its dependencies. Build the
# standalone staticlib with the same host compiler and panic strategy.
host=$(rustc -vV | sed -n 's/^host: //p')
unset CARGO_ENCODED_RUSTFLAGS
RUSTFLAGS="-C panic=abort" cargo build --locked --release --lib \
    --target "$host" --target-dir "$tmp/target"
release="$tmp/target/$host/release"
subtle=("$release"/deps/libsubtle-*.rlib)
rustc --edition=2024 --crate-type=staticlib --target "$host" -C opt-level=3 -C panic=abort \
    -L "dependency=$release/deps" -L "dependency=$tmp/target/release/deps" \
    --extern "curve448=$release/libcurve448.rlib" \
    --extern "subtle=${subtle[0]}" "$tmp/audit.rs" -o "$tmp/driver/libaudit.a"

gcc -g -O2 "$tmp/driver/main.c" "$tmp/driver/libaudit.a" -o "$tmp/driver/audit"
valgrind --error-exitcode=1 --track-origins=yes "$tmp/driver/audit"

echo "PASS: ctgrind reported 0 Valgrind errors."
