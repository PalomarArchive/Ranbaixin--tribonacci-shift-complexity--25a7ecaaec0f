#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build LowerSolution
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose Cycles
lake env leanchecker --verbose Probes
lake env leanchecker --verbose FactorialSolution
lake env leanchecker --verbose BinaryTree
lake env leanchecker --verbose BinaryProbe
lake env leanchecker --verbose BinarySolution
lake env leanchecker --verbose LowerSolution
lake env lean LowerChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import LowerSolution
#print axioms FactorBound.factorial_lower
#print axioms FactorBound.binary_lower
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorBound.factorial_lower', 'FactorBound.binary_lower']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 2
test "$(grep -ic "error:" <<<"$error")" = 2
grep -Fq -- 't.factorial ≤ n' <<<"$error"
grep -Fq -- 't.factorial + 1 ≤ n' <<<"$error"
grep -Fq -- '∏ i, p i ≤ n' <<<"$error"
grep -Fq -- '∏ i, p i + 1 ≤ n' <<<"$error"
printf "%s\n" "Both negative type checks passed."
