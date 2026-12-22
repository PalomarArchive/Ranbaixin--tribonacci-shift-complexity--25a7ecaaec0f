#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
for m in Digits Rotation Separation Lower Reach Minimal Count Jump Formula Conjecture Small Parity Counters Linear Solution; do lake env leanchecker --verbose "$m"; done
lake env lean Challenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms FibShift.exact_msd
#print axioms FibShift.small_msd
#print axioms FibShift.fibonacci_regular
#print axioms FibShift.exact_domain
#print axioms FibShift.morphic_word
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.exact_msd', 'FibShift.small_msd', 'FibShift.fibonacci_regular', 'FibShift.exact_domain', 'FibShift.morphic_word']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
bad=$(mktemp)
trap 'rm -f "$bad"' EXIT
if lake env lean --stdin < negative.in >"$bad" 2>&1; then exit 1; fi
grep -F '1 ≤ s' "$bad"
grep -F '2 ≤ s' "$bad"
