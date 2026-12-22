#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build MultiSolution
lake env leanchecker --verbose MultiSolution
lake env lean MultiChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import MultiSolution
#print axioms Multinacci.logarithmic
#print axioms Multinacci.lower
#print axioms Multinacci.fibonacci
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Multinacci.logarithmic', 'Multinacci.lower', 'Multinacci.fibonacci']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS
