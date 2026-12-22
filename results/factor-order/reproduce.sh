#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build FactorOrder
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose PeriodTest
lake env leanchecker --verbose WheelTree
lake env leanchecker --verbose WheelProbe
lake env leanchecker --verbose WheelBound
lake env leanchecker --verbose WheelBoxes
lake env leanchecker --verbose WheelMark
lake env leanchecker --verbose PhaseBound
lake env leanchecker --verbose Reset
lake env leanchecker --verbose WheelBudget
lake env leanchecker --verbose WheelMaximum
lake env leanchecker --verbose Cost
lake env leanchecker --verbose FactorOrder
lake env lean OrderChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import FactorOrder
#print axioms FactorBound.Unanimity.lcm_lower
#print axioms FactorBound.Unanimity.phase_lower
#print axioms FactorBound.above_landau
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FactorBound.Unanimity.lcm_lower', 'FactorBound.Unanimity.phase_lower', 'FactorBound.above_landau']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- 'lcm_lower p hk hp varied' <<<"$error"
grep -Fq -- 'Finset.univ.lcm p + 1 ≤ n' <<<"$error"
grep -Fq -- 'phase_lower p hk hp cop varied' <<<"$error"
grep -Fq -- '/ 2 + 2) * ∏ i, p i ≤ n' <<<"$error"
grep -Fq -- 'above_landau k m hk hm' <<<"$error"
grep -Fq -- 'm ^ 2 + 1 ≤ n' <<<"$error"
printf "%s\n" "Three negative type checks passed."
