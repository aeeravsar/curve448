#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
check_only=0
if [[ "${1:-}" == "--check" ]]; then
  check_only=1
elif [[ $# -gt 0 ]]; then
  echo "Usage: $0 [--check]" >&2
  exit 2
fi
if [[ -n "${AENEAS_BIN:-}" ]]; then
  export PATH="$AENEAS_BIN:$PATH"
fi
if ! command -v charon >/dev/null 2>&1 || ! command -v aeneas >/dev/null 2>&1; then
  echo "ERROR: charon and aeneas must be on PATH (or set AENEAS_BIN)" >&2
  exit 1
fi

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

roots=(
  field::FieldElement::from_u64
  field::FieldElement::from_bytes_mod_p
  field::FieldElement::from_bytes_canonical
  field::FieldElement::subtract_modulus
  field::FieldElement::canonical
  field::FieldElement::to_bytes
  field::FieldElement::add
  field::FieldElement::sub
  field::FieldElement::neg
  field::FieldElement::mul
  field::FieldElement::mul_four
  field::FieldElement::square
  field::FieldElement::mul_small
  field::FieldElement::carry_reduce
  field::FieldElement::pow_p_minus_3_div_4
  field::FieldElement::square_n
  field::FieldElement::invert
  field::FieldElement::batch_invert
  field::FieldElement::sqrt_ratio_m1
  field::FieldElement::is_negative
  field::FieldElement::ct_abs
  field::FieldElement::is_zero
  '{impl subtle::ConstantTimeEq for curve448::field::FieldElement}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::field::FieldElement}::conditional_select'

  scalar::Scalar::from_u64
  scalar::Scalar::MINUS_ONE
  scalar::Scalar::to_bytes
  scalar::Scalar::from_canonical_bytes
  scalar::Scalar::from_bytes_mod_order
  scalar::Scalar::from_bytes_mod_order_wide
  scalar::Scalar::from_bytes_mod_order_114
  scalar::Scalar::add
  scalar::Scalar::sub
  scalar::Scalar::neg
  scalar::Scalar::mul
  scalar::Scalar::invert
  scalar::Scalar::is_zero
  scalar::Scalar::bit
  scalar::reduce_wide
  '{impl subtle::ConstantTimeEq for curve448::scalar::Scalar}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::scalar::Scalar}::conditional_select'

  montgomery::ladder_step
  montgomery::x448
  montgomery::x448_base
  montgomery::diffie_hellman
  montgomery::MontgomeryPoint::mul_clamped
  '{impl subtle::ConstantTimeEq for curve448::montgomery::MontgomeryPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::montgomery::MontgomeryPoint}::conditional_select'
  '{impl subtle::ConstantTimeEq for curve448::montgomery::SharedSecret}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::montgomery::SharedSecret}::conditional_select'

  edwards::EdwardsPoint::add
  edwards::EdwardsPoint::sub
  edwards::EdwardsPoint::double
  '{impl core::ops::arith::Neg for curve448::edwards::EdwardsPoint}::neg'
  '{impl core::ops::arith::Sub for curve448::edwards::EdwardsPoint}::sub'
  edwards::EdwardsPoint::to_extended
  edwards::EdwardsPoint::from_extended
  edwards::EdwardsPoint::mul_scalar
  edwards::EdwardsPoint::mul_base
  edwards::EdwardsPoint::vartime_double_scalar_mul_basepoint
  edwards::EdwardsPoint::vartime_multiscalar_mul
  edwards::EdwardsPoint::mul_by_cofactor
  edwards::EdwardsPoint::is_torsion_free
  edwards::EdwardsPoint::compress
  '{impl subtle::ConstantTimeEq for curve448::edwards::EdwardsPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::edwards::EdwardsPoint}::conditional_select'
  edwards::CompressedEdwardsY::decompress
  '{impl subtle::ConstantTimeEq for curve448::edwards::CompressedEdwardsY}::ct_eq'

  decaf::DecafPoint::compress
  decaf::DecafPoint::GENERATOR
  decaf::DecafPoint::map
  decaf::DecafPoint::from_uniform_bytes
  decaf::DecafPoint::add
  decaf::DecafPoint::sub
  decaf::DecafPoint::double
  decaf::DecafPoint::neg
  decaf::DecafPoint::mul_scalar
  decaf::DecafPoint::mul_base
  decaf::DecafPoint::vartime_double_scalar_mul_basepoint
  decaf::DecafPoint::vartime_multiscalar_mul
  '{impl subtle::ConstantTimeEq for curve448::decaf::DecafPoint}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::decaf::DecafPoint}::conditional_select'
  decaf::CompressedDecaf::decompress
  '{impl subtle::ConstantTimeEq for curve448::decaf::CompressedDecaf}::ct_eq'
  '{impl subtle::ConditionallySelectable for curve448::decaf::CompressedDecaf}::conditional_select'

  shake256::keccak_f1600
  shake256::Shake256::new
  shake256::Shake256::update
  shake256::Shake256::finalize_into

  ed448::SigningKey::from_bytes
  ed448::SigningKey::to_bytes
  ed448::SigningKey::verifying_key
  ed448::SigningKey::sign
  ed448::SigningKey::sign_with_context
  ed448::SigningKey::sign_prehashed
  ed448::VerifyingKey::from_bytes
  ed448::VerifyingKey::to_bytes
  ed448::VerifyingKey::verify
  ed448::VerifyingKey::verify_with_context
  ed448::VerifyingKey::verify_prehashed
  ed448::VerifyingKey::verify_strict
  ed448::VerifyingKey::is_strict_key
  ed448::Signature::from_bytes
  ed448::Signature::to_bytes
  ed448::expand_seed_hash
  ed448::public_key_from_scalar
  ed448::assemble_signature
  ed448::decode_signature
  ed448::verify_equation
)
args=()
for root in "${roots[@]}"; do
  if [[ "$root" == "{impl "* ]]; then
    args+=("--start-from=$root")
  else
    args+=("--start-from=curve448::$root")
  fi
done

echo "==> Extracting curve448 cryptographic MIR with Charon"
# Option::copied has MIR in the default sysroot but no Aeneas builtin.
charon cargo --preset=aeneas --sysroot default "${args[@]}" \
  --opaque=subtle --opaque=zeroize \
  --include='core::option::_::copied' \
  --dest-file "$tmp/curve448_core.llbc"

echo "==> Translating MIR to Lean 4 with Aeneas"
mkdir -p verification/proofs/Curve448Core
aeneas -backend lean -split-files -warnings-as-errors -no-progress-bar \
  -dest "$tmp/lean" "$tmp/curve448_core.llbc"

for part in Types Funs; do
  models="verification/proofs/Curve448Core/${part}External.lean"
  template="$tmp/lean/${part}External_Template.lean"
  if [[ -f "$template" ]]; then
    missing=$(comm -23 <(awk '/^axiom / {print $2}' "$template" | sort -u) \
      <(awk '/^(def|structure) / {print $2}' "$models" | sort -u))
    if [[ -n "$missing" ]]; then
      printf 'ERROR: unmodeled external declarations in %s\n%s\n' "$part" "$missing" >&2
      exit 1
    fi
  fi
done

for part in Types Funs; do
  sed 's/[[:blank:]]*$//' "$tmp/lean/$part.lean" > "$tmp/lean/$part.norm.lean"
  if [[ "$check_only" -eq 1 ]]; then
    if ! diff -u "verification/proofs/Curve448Core/$part.lean" "$tmp/lean/$part.norm.lean"; then
      echo "ERROR: committed verification/proofs/Curve448Core/$part.lean is out of sync with Rust MIR" >&2
      exit 1
    fi
  else
    cp "$tmp/lean/$part.norm.lean" "verification/proofs/Curve448Core/$part.lean"
  fi
done
if [[ "$check_only" -eq 1 ]]; then
  echo "==> Verified verification/proofs/Curve448Core/{Types,Funs}.lean match fresh Rust MIR extraction"
else
  echo "==> Updated verification/proofs/Curve448Core/{Types,Funs}.lean"
fi
