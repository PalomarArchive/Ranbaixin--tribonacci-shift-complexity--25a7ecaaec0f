#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c SHA256SUMS
lake exe cache get
lake build ExactPower
lake env leanchecker --verbose FactorialInput
lake env leanchecker --verbose Marker
lake env leanchecker --verbose Absence
lake env leanchecker --verbose Suffix
lake env leanchecker --verbose Live
lake env leanchecker --verbose Realize
lake env leanchecker --verbose MarkerState
lake env leanchecker --verbose PowerAtoms
lake env leanchecker --verbose Positive
lake env leanchecker --verbose DigitAtoms
lake env leanchecker --verbose NodeDigits
lake env leanchecker --verbose NodePath
lake env leanchecker --verbose Residual
lake env leanchecker --verbose Split
lake env leanchecker --verbose Minimum
lake env leanchecker --verbose Counting
lake env leanchecker --verbose Small
lake env leanchecker --verbose ZeroHistory
lake env leanchecker --verbose ZeroTable
lake env leanchecker --verbose Transfer
lake env leanchecker --verbose Systems
lake env leanchecker --verbose Formula
lake env leanchecker --verbose TraceWords
lake env leanchecker --verbose Combine
lake env leanchecker --verbose Language
lake env leanchecker --verbose EdgeSet
lake env leanchecker --verbose Certified
lake env leanchecker --verbose Vertices
lake env leanchecker --verbose Edges2
lake env leanchecker --verbose Edges3
lake env leanchecker --verbose Edges4
lake env leanchecker --verbose Edges5
lake env leanchecker --verbose Edges6
lake env leanchecker --verbose Edges7
lake env leanchecker --verbose Edges8
lake env leanchecker --verbose Edges9
lake env leanchecker --verbose Blocks
lake env leanchecker --verbose Rows
lake env leanchecker --verbose Calculation
lake env leanchecker --verbose Radices
lake env leanchecker --verbose Cases2
lake env leanchecker --verbose Cases3
lake env leanchecker --verbose Cases4
lake env leanchecker --verbose Cases5
lake env leanchecker --verbose ExactPower
lake env lean ChallengeDraft.lean
out=$(lake env lean --stdin <<'LEAN'
import ExactPower
#print axioms MarkerExact.lower
#print axioms MarkerExact.attain
LEAN
)
printf '%s\n' "$out"
python3 - "$out" <<'PY'
import sys, re
roots=['MarkerExact.lower', 'MarkerExact.attain']
for r in roots:
    match = re.search(re.escape("'"+r+"' depends on axioms: [")+r"([^\]]*)\]",sys.argv[1])
    if not match or set(match[1].split(", ")) - {"propext","Classical.choice","Quot.sound"}:
        raise SystemExit("missing or unexpected axiom audit for "+r)
PY
sha256sum -c SHA256SUMS

if error=$(lake env lean --stdin < Negative.txt 2>&1); then exit 1; fi
test "$(grep -ic "error: .*type mismatch" <<<"$error")" = 3
test "$(grep -ic "error:" <<<"$error")" = 3
grep -Fq -- 'lower k s hk r start f out correct' <<<"$error"
grep -Fq -- '≤ 5 *' <<<"$error"
grep -Fq -- 'attain k s hk' <<<"$error"
grep -Fq -- 'sixTimes k s + 1' <<<"$error"
grep -Fq -- 'k ^ (s + 1)' <<<"$error"
printf "%s\n" "Three negative type checks passed."
