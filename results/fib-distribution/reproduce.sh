#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Distribution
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
lake env lean DistributionChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Distribution
#print axioms FibShift.Distribution.bounds
#print axioms FibShift.Distribution.endpoints
#print axioms FibShift.Distribution.last_iff
#print axioms FibShift.Distribution.tail
#print axioms FibShift.Distribution.frequency
#print axioms FibShift.Distribution.total
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.Distribution.bounds', 'FibShift.Distribution.endpoints', 'FibShift.Distribution.last_iff', 'FibShift.Distribution.tail', 'FibShift.Distribution.frequency', 'FibShift.Distribution.total']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 2
test "$(grep -ic "error:" <<<"$error")" = 2
grep -Fq -- 'fib (k - j + 1)' <<<"$error"
grep -Fq -- 'fib (k - j)' <<<"$error"
grep -Fq -- ' + 1 = ' <<<"$error"
grep -Fq -- ' + 2 = ' <<<"$error"
printf "%s\n" "Both negative type checks passed."
