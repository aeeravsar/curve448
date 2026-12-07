#!/usr/bin/env bash
set -euo pipefail
export LC_ALL=C

cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.."
audit_dir=$(mktemp -d)
trap 'rm -rf -- "$audit_dir"' EXIT

cargo rustc --quiet --locked --release --lib --target-dir "$audit_dir" -- \
    -C debuginfo=1 -C symbol-mangling-version=v0 --emit=obj

shopt -s nullglob
objects=("$audit_dir"/release/deps/curve448-*.o)
if (( ${#objects[@]} != 1 )); then
    echo "ERROR: expected one curve448 release object, found ${#objects[@]}" >&2
    exit 1
fi

objdump -f "${objects[0]}" > "$audit_dir/header"
if ! awk '/^architecture: i386:x86-64,/ { found = 1 } END { exit !found }' "$audit_dir/header"; then
    echo "ERROR: the curve448 release object must be x86-64" >&2
    exit 1
fi

objdump -d --demangle --reloc --no-show-raw-insn --wide --line-numbers --inlines \
    --disassemble-zeroes "${objects[0]}" > "$audit_dir/disassembly"

python3 - "$audit_dir/disassembly" <<'PY'
from collections import Counter, defaultdict
import re
import sys


required = {
    "field::FieldElement::add", "field::FieldElement::sub", "field::FieldElement::mul",
    "field::FieldElement::square", "field::FieldElement::batch_invert",
    "field::FieldElement::canonical", "field::FieldElement::sqrt_ratio_m1",
    "scalar::Scalar::add", "scalar::Scalar::sub", "scalar::reduce_wide",
    "montgomery::x448", "montgomery::ladder_step",
    "edwards::EdwardsPoint::add", "edwards::EdwardsPoint::double",
    "edwards::EdwardsPoint::add_affine", "edwards::EdwardsPoint::mul_base",
    "edwards::EdwardsPoint::is_torsion_free", "edwards::EdwardsPoint::odd_multiples::<8>",
    "edwards::EdwardsPoint::mul_scalar", "decaf::DecafPoint::compress",
    "decaf::CompressedDecaf::decompress",
    "shake256::keccak_f1600", "shake256::Shake256::new", "shake256::Shake256::update",
    "shake256::Shake256::absorb_block", "shake256::Shake256::finalize_into::<64>",
    "shake256::Shake256::finalize_into::<114>",
    "<curve448::shake256::Shake256 as core::clone::Clone>::clone",
    "<curve448::shake256::Shake256 as zeroize::Zeroize>::zeroize",
    "core::ptr::drop_glue::<curve448::shake256::Shake256>",
}

# Constant-time functions that legitimately contain fixed public loops or
# public length/index checks. Branch secret-independence for these functions
# is verified across compiler versions by scripts/audit-ctgrind.sh (Valgrind
# Memcheck taint analysis). All other audited symbols must have zero
# conditional jumps.
public_loop_functions = {
    "field::FieldElement::batch_invert",
    "field::FieldElement::pow_p_minus_3_div_4",
    "scalar::Scalar::bit",
    "scalar::Scalar::from_bytes_mod_order_wide",
    "scalar::Scalar::from_bytes_mod_order_114",
    "scalar::Scalar::mul",
    "scalar::Scalar::invert",
    "edwards::EdwardsPoint::mul_scalar",
    "edwards::EdwardsPoint::mul_base",
    "edwards::EdwardsPoint::is_torsion_free",
    "montgomery::diffie_hellman",
    "montgomery::x448",
    "shake256::keccak_f1600",
    "shake256::Shake256::update",
    "shake256::Shake256::absorb_block",
    "shake256::Shake256::finalize_into::<64>",
    "shake256::Shake256::finalize_into::<114>",
    "<curve448::shake256::Shake256 as zeroize::Zeroize>::zeroize",
    "core::ptr::drop_glue::<curve448::shake256::Shake256>",
}

# GNU objdump shows the Rust v0 linkage name for DWARF callers in an inline
# stack. Match both that name's final identifier and the demangled leaf name.
inline_helpers = {
    "field::FieldElement::canonical": ("<curve448::field::FieldElement>::canonical:", "9canonical)"),
    "montgomery::ladder_step": ("curve448::montgomery::ladder_step:", "11ladder_step)"),
    "shake256::Shake256::new": ("<curve448::shake256::Shake256>::new:", "8Shake2563new)"),
    "<curve448::shake256::Shake256 as core::clone::Clone>::clone": (
        "<curve448::shake256::Shake256 as core::clone::Clone>::clone:", None,
    ),
}
symbol = re.compile(r"^([0-9a-f]+) <(.+)>:$")
instruction = re.compile(r"^\s*([0-9a-f]+):\s+([a-z].*)$")
prefix = re.compile(r"^(?:(?:rex(?:\.[A-Z]+)?|data16|addr32|bnd|notrack|lock|rep\w*|[cdefgs]s)\s+)+")
division = re.compile(r"i?div[bwlq]?")
division_helper = re.compile(r"\b__(?:u?div(?:mod)?|u?mod)(?:di|ti)[34]\b")


def audited_symbol(name):
    name = re.sub(r"<(curve448::\w+::\w+)>(?=::)", r"\1", name).removeprefix("curve448::")
    name = name.replace("core::ptr::drop_in_place::<", "core::ptr::drop_glue::<", 1)
    if name.startswith(("field::FieldElement::", "scalar::", "montgomery::")):
        return name
    if name.split(".", 1)[0] in required:
        return name
    if re.match(r"^<curve448::(?:field::FieldElement|scalar::Scalar) as subtle::", name):
        return name
    return None


counts = defaultdict(Counter)
standalone = set()
errors = []
function = None
start = 0
inline = set()
in_instructions = False

with open(sys.argv[1], encoding="utf-8") as disassembly:
    for line in disassembly:
        line = line.rstrip()
        match = symbol.fullmatch(line)
        if match or line.startswith("Disassembly of section "):
            function = audited_symbol(match[2]) if match else None
            start = int(match[1], 16) if match else 0
            if function:
                standalone.add(function)
            inline.clear()
            in_instructions = False
            continue

        match = instruction.fullmatch(line)
        if not match:
            if not line:
                continue
            if in_instructions:
                inline.clear()
                in_instructions = False
            for name, (leaf, caller) in inline_helpers.items():
                if line == leaf or (caller and line.startswith("inlined by ") and line.endswith(caller)):
                    inline.add(name)
            continue

        in_instructions = True
        names = inline | {function} if function else inline

        offset = int(match[1], 16) - start
        # Strip address comments and inline relocation annotations from operands.
        assembly = re.split(r"\s+[0-9a-f]+: R_X86_64_|\s+#", match[2], maxsplit=1)[0]
        assembly = " ".join(prefix.sub("", assembly).split())
        opcode, _, _ = assembly.partition(" ")
        is_division = bool(division.fullmatch(opcode))
        is_jump = (
            opcode.startswith("j") and not re.fullmatch(r"jmp[bwlq]?", opcode)
            or opcode.startswith("loop")
        )

        for name in sorted(names):
            count = counts[name]
            count["instructions"] += 1
            if is_division or division_helper.search(line):
                count["division"] += is_division
                errors.append(f"{name} at +{offset:#x}: integer division: {line.strip()}")
            if is_jump:
                count["jumps"] += 1
                if name not in public_loop_functions:
                    errors.append(
                        f"{name} at +{offset:#x}: unexpected conditional jump in branchless function: {assembly}"
                    )

for name in sorted((required | standalone) - counts.keys()):
    errors.append(f"{name}: no compiled instructions found")

labels = {
    name: name.replace("<curve448::", "<", 1) + ("" if name in standalone else " (inlined)")
    for name in counts
}
width = max(map(len, labels.values()), default=len("Function"))
print(f"{'Function':{width}}  {'Instructions':>12}  {'div/idiv':>8}  {'Cond. jumps':>12}")
for name, count in sorted(counts.items()):
    print(f"{labels[name]:{width}}  {count['instructions']:12}  {count['division']:8}  {count['jumps']:12}")

if errors:
    sys.stdout.flush()
    for error in errors:
        print(f"ERROR: {error}", file=sys.stderr)
    sys.exit(1)
print("PASS: zero integer divisions and zero conditional jumps in branchless functions.")
PY
