#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Aggregate
lake env leanchecker --verbose Digits
lake env leanchecker --verbose Rotation
lake env leanchecker --verbose Separation
lake env leanchecker --verbose Lower
lake env leanchecker --verbose Reach
lake env leanchecker --verbose Minimal
lake env leanchecker --verbose Count
lake env leanchecker --verbose Jump
lake env leanchecker --verbose Formula
lake env leanchecker --verbose Conjecture
lake env leanchecker --verbose Small
lake env leanchecker --verbose Parity
lake env leanchecker --verbose Counters
lake env leanchecker --verbose Linear
lake env leanchecker --verbose Solution
lake env leanchecker --verbose Distribution
lake env leanchecker --verbose Prefix
lake env leanchecker --verbose DigitMass
lake env leanchecker --verbose DigitTotals
lake env leanchecker --verbose DigitWeights
lake env leanchecker --verbose Aggregate
lake env lean AggregateChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Aggregate
#print axioms FibShift.Distribution.all_prefixes
#print axioms FibShift.Distribution.outside
#print axioms FibShift.Distribution.cutoff_weights
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.Distribution.all_prefixes', 'FibShift.Distribution.outside', 'FibShift.Distribution.cutoff_weights']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- '2 * h + 1' <<<"$error"
grep -Fq -- '2 * h + 2' <<<"$error"
grep -Fq -- 'ev 3 z + 4' <<<"$error"
grep -Fq -- 'ev 3 z + 5' <<<"$error"
grep -Fq -- ' j = 1' <<<"$error"
grep -Fq -- ' j = 0' <<<"$error"
printf "%s\n" "All three negative type checks passed."
