#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build OverRing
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
lake env leanchecker --verbose ZeroDigits
lake env leanchecker --verbose Hankel
lake env leanchecker --verbose LegalDigits
lake env leanchecker --verbose LegalRank
lake env leanchecker --verbose HankelInverse
lake env leanchecker --verbose OverRing
lake env lean OverChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import OverRing
#print axioms FibShift.LegalSeries.minimal_dimension
#print axioms FibShift.Over.minimal_zero
#print axioms FibShift.Over.minimal_legal
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.LegalSeries.minimal_dimension', 'FibShift.Over.minimal_zero', 'FibShift.Over.minimal_legal']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: type mismatch" <<<"$error")" = 3
grep -Fq "IsLeast (ZeroDimensions R) 9" <<<"$error"
grep -Fq "IsLeast (ZeroDimensions R) 8" <<<"$error"
grep -Fq "IsLeast (LegalDimensions R) 6" <<<"$error"
grep -Fq "IsLeast (LegalDimensions R) 5" <<<"$error"
grep -Fq "IsLeast Dimensions 6" <<<"$error"
grep -Fq "IsLeast Dimensions 5" <<<"$error"
