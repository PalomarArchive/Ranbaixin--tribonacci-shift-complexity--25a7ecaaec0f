#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Solution
for m in Input Profile CarryStep Solution; do lake env leanchecker --verbose "$m"; done
lake env lean Challenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Solution
#print axioms FactorBound.factor_upper
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorBound.factor_upper']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
bad=$(mktemp)
trap 'rm -f "$bad"' EXIT
if lake env lean --stdin < negative.in >"$bad" 2>&1; then exit 1; fi
grep -F '1 ≤ k' "$bad"
grep -F '2 ≤ k' "$bad"
