#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build PointSolution
lake env leanchecker --verbose MultinacciSpec
lake env leanchecker --verbose LayerBound
lake env leanchecker --verbose MultiCut
lake env leanchecker --verbose MultiGrowth
lake env leanchecker --verbose CanonicalPoint
lake env leanchecker --verbose Phase
lake env leanchecker --verbose PointSolution
lake env lean PointChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import PointSolution
#print axioms Multinacci.CanonicalPoint.complete
#print axioms Multinacci.CanonicalPoint.same_budget
#print axioms Multinacci.CanonicalPoint.full_bound
#print axioms Multinacci.CanonicalPoint.inclusive
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['Multinacci.CanonicalPoint.complete', 'Multinacci.CanonicalPoint.same_budget', 'Multinacci.CanonicalPoint.full_bound', 'Multinacci.CanonicalPoint.inclusive']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
grep -qi "type mismatch" <<<"$error"
grep -Fq "d + 1 ≤ n" <<<"$error"
grep -Fq "d ≤ n" <<<"$error"
