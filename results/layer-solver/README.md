# Computing the exact orbit of coded block relations

Give each of n letters a list of the same length k. At level i, iterate
list substitution i times, then replace each letter by its colour. Two
letters are equivalent if their resulting lists agree, in order. Keep
the labels of all letters. No reachability condition is imposed.

The algorithm computes the first index s of the cycle and its least
positive period P. There are exactly s+P distinct relations. It never
needs to enumerate the orbit or expand a list of length k^i.

## What the four comparison theorems say

* `NP13.measure_spec` recovers the level relation. The vertices are ordered
  letter pairs, including the diagonal. There is an edge for each
  simultaneous column move. Boolean squaring and a possible extra step
  compute exact-length reachability. The output test requires equal
  colours at every reachable endpoint. At length zero only the starting
  pair matters. An empty column alphabet gives the universal relation
  at every positive length.
* `NP13.analyse` supplies this test to the solver. Its period is positive.
  Two levels i and i+e, with e positive, agree exactly when i is at least
  s and e is a multiple of P. The theorem also gives the cardinality of
  the range of the literal list relations.
* `NP13.query_bound` gives a decision tree for the solver with any
  comparison oracle. Put M = binom(n,2) and T = max(1,n−2) M.
  At most T + M(M+1)/2 comparisons suffice. All queried layers are
  at most T + M!, strictly below 2^(max(T,M²)+1). This bound measures
  calls to the comparator. It gives no time bound on compiled Lean code.
  The correctness theorem uses the specific comparator proved above.
* `NP13.at_certificate_iff` characterizes a proposed pair s,P by a
  finite test. Require P positive and equality at levels s and s+P.
  When s is positive, require inequality one level earlier. Finally
  for every distinct prime divisor p of P require inequality at levels
  s and s+P/p. This needs at most two comparisons plus one per prime
  divisor once all such divisors are known. Omitting the prime checks
  would admit P=2 even for a constant orbit.

## Why the search ends

The earlier [period classification](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/bb3c480ec7606e548749d6b504dcf32879a9cf41/results/layer-cycles)
gives s ≤ T and P dividing M!. At level T, a positive shift passes
the equality test exactly when P divides it. Start with c=M!.
For j descending from M to 1, find the largest f dividing j and c such
that c/f passes. Replace c by c/f. If c=Pq at the start of a step then
f=gcd(j,q). Thus q dividing j! implies q/f divides (j−1)!, and c ends
at P. Decrease T while the previous layer agrees with its P-shift,
stopping at the first failure or at zero. The answer is s.
Neither the scan nor the Boolean layer test needs a factorization of P.

## Scope and prior work

Nicolas and Pritykin, [Section 4.1 and Theorem 19](https://pritykinlab.github.io/files/2009-ijfcs-morphic.pdf#page=11),
use the relation, eventual periodicity and a pair graph. The vector
of disagreeing pairs is a Boolean matrix orbit, a special case of
max–min algebra. Polynomial algorithms for entire orbit periods are
known from [Gavalec](https://doi.org/10.1016/S0166-218X(99)00174-2)
and [Semančíková](https://doi.org/10.1016/j.laa.2005.09.009).
The contribution here is a verified solver for the original morphism
input, the comparison bound and an independent minimality criterion.
The first sixteen solution modules are unchanged from the preceding
classification. No asymptotic extremal claim is part of this result.

## Reproduction

From this directory run `bash reproduce.sh` with Git, Bash, elan,
Python 3 and GNU coreutils. The first build fetches pinned dependencies.
The script checks SHA256, builds both sides, replays the 24 solution
modules and audits four roots. Only `AlgorithmChallenge.lean` uses
intentional placeholders. The solution never imports the challenge.
Local comparison used Lean, con-ron and NanoDa. See `VALIDATION.json`,
`comparator.json` and the
[comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

The four negative tests shift a layer by one, increase the count, replace the comparison allowance by zero and omit the prime tests. Each fails type checking.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
