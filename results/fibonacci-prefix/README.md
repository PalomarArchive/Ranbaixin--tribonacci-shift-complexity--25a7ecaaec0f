# Exact counts and sums for Fibonacci shifts up to any cutoff

For a shift s let N(s) be the minimum number of states of a partial output
machine that returns the last Zeckendorf digit of i+s on each legal input
for position i. Digits arrive most significant first. Leading zeros and the
empty input are allowed, and illegal inputs are unconstrained. A legal word
has no adjacent ones. Place weights from the units end are F(2), F(3), ...
with F(0) = 0 and F(1) = 1.

Write k(s) for the number of digits of s without padding. The excess
D(s) = N(s) - k(s) compares the minimum with the length of that shift.
For an integer X >= 2 set K = k(X), so F(K+1) <= X < F(K+2). Among the
X-1 shifts from 2 through X let H(j) count those with D(s) >= j and let
M be the sum of their excesses over the entire sample.

## Three results in `FibShift.Distribution`

**`all_prefixes`** gives the following identities for every X >= 2.
Each tail formula holds simultaneously for 2 <= j <= K.

When X+1 = F(K+2), the final block is complete.

    H(j) + 2 = F(K-j+4)
    M + 2K + 1 = 2(X-1) + F(K+3)

Otherwise a single legal word z of length K-2 represents F(K+2)-2-X.
Let V(z) be its value, J(z) its value with every Fibonacci index increased
by one, and w(z) its number of ones. The operation drop(z,r) removes the
r lowest digits, then assigns the remaining digits weights starting at F(2).

    H(j) + 3 + V(drop(z,j-2)) = F(K-j+4)
    M + 3(K-2) + J(z) + 5 = 2(X-1) + F(K+3) + 2w(z)

**`outside`** gives H(j) = 0 for j > K. For j <= 2 the earlier block
bounds give H(j) = X-1.

**`cutoff_weights`** states that for each K >= 3 and natural number h
there is an incomplete cutoff of length K with w(z) = h exactly when
2h+2 <= K. For example, X = 5 has K = 4 and z represents one. Its digits
in Lean's units-first order are [1,0]. Then H(2) = 4, H(3) = 2, H(4) = 0
and M = 10. At X = 2 the complete case gives H(2) = 1 and M = 2.

These three statements concern finite integer identities. Real error
bounds, limiting laws and accumulation sets are separate paper arguments.

## Proof and sources

The [exact minimum for one shift](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd) and the
[distribution over a complete block](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/4519c5a357499249b727accfb11424924063e07b/results/fib-distribution) supply the first
sixteen solution modules unchanged. Five additional modules treat an
arbitrary stopping point. `Prefix` counts tails by deleting low digits.
`DigitMass` and `DigitTotals` sum the corrections. `DigitWeights` constructs
words of a prescribed weight. `Aggregate` combines the identities and
proves the exact restriction on possible weights.

[Korea Superintelligence Labs, Remark 6.7](https://lean.up.railway.app/papers/fib-shift-msd-v1.pdf) reports
empirical frequencies and a mean excess. [Moradi, Popoli, Shallit and
Vukusic](https://arxiv.org/abs/2603.18858v1) give background on the state bound. [Griffiths,
Fixed-Term Zeckendorf Representations, Lemma 3.1](https://fq.math.ca/Papers1/52-4/Griffiths4292014.pdf#page=2) gives
a related count by largest summand with the least summand fixed.

## Reproduction

With Bash, Git, elan, Python 3 and GNU coreutils installed, run
`bash reproduce.sh` from this directory. Initial setup fetches the pinned
dependencies. The script checks the file digests, builds `Aggregate`,
replays the 21 solution modules with leanchecker and audits the three
roots. `AggregateChallenge.lean` imports only Mathlib. Its three placeholders
are outside the solution. `Negative.txt` is separate from both import trees.

The three negative checks replace the empty tail count by one, change the weight condition to 2h+1 <= K and replace the constant 5 by 4 in the partial sum identity. Lean rejects all three proof applications.

`VALIDATION.json` records the local proof checks. To repeat the additional
kernel comparisons, use `comparator.json` with the
[pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
