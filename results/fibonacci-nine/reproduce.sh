#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build Hankel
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
lake env lean HankelChallenge.lean
out=$(lake env lean --stdin <<'LEAN'
import Hankel
#print axioms FibShift.ZeroExtension.minimal_dimension
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['FibShift.ZeroExtension.minimal_dimension']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
grep -qi "type mismatch" <<<"$error"
grep -Fq "IsLeast Dimensions 9" <<<"$error"
grep -Fq "IsLeast Dimensions 8" <<<"$error"
