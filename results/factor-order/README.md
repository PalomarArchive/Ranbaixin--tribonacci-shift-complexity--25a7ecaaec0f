# Fixed-base factor comparison beyond the maximum order of a permutation

For every integer base k >= 2 and budget m >= 1, there is a binary-output generator with at most m states for which every correct partial deterministic factor-equality automaton needs at least m squared states. For the same generator and m >= 2 it also needs strictly more states than the order of any permutation of m letters. Inputs are synchronous, padded and read most significant digit first.

## Model

A deterministic generator with output computes h(i) from every base-k
word for i, including padded words and the empty word for zero. Each input
column of the comparison automaton gives one digit each of a, b and l.
Acceptance means that h(a+j) = h(b+j) for all 0 <= j < l. This includes
the empty factors. A missing transition rejects every continuation.

## Three comparison targets

Take u >= 2 integers p(i) >= 2, not all equal. Write S for their sum
and L for their least common multiple.

1. `FactorBound.Unanimity.lcm_lower` builds a generator on S+u states
   forcing at least L comparator states. Repetitions are allowed.
2. `FactorBound.Unanimity.phase_lower` assumes pairwise coprimality.
   With the same state budget it forces at least
   (1 + sum_i floor((p(i)-1)/2)) times the product of the p(i).
3. `FactorBound.above_landau` gives the simultaneous bound in the
   opening paragraph. The formal statement quantifies over every list
   of positive integers of sum at most m. Its lcm is the order of a
   permutation with these cycle lengths, padded with fixed points.
   Conversely the cycle lengths of every permutation occur among
   the allowed lists. The empty list has lcm one.

## Proof outline

A leading-zero state and a chain of u-1 selectors feed u cycles. Their
entry phases compensate for the length of each route. Appending r zero
columns to a query (1,b,1) compares blocks of length k^r. For r >= u-1
the left block exhibits all divisibility indicators [p(i) divides r].
The address b can make the right block a constant test on a chosen
cycle with a chosen phase. At zero phase the test of equality reduces
to unanimity of the indicators. Its least period is L by `PeriodTest`.
There are L distinguishable prefixes, each with an accepting continuation.

For coprime lengths, a nonzero phase c < p(i)/2 excludes two residue
classes on its cycle and one on every other cycle. The allowed residue
sets recover both the marked cycle and c up to translation. The restriction
to less than half a turn removes the reflection ambiguity. The Chinese
remainder theorem realizes the separating continuations. The unmarked
case has a full projection on each coordinate and is separate.

For the budget theorem, replace a list by the maximal prime powers in
its lcm. Their sum does not increase. With at least three powers, omit
the third largest to pay for the selectors. The two largest make the
phase multiplier strictly greater than the omitted power. For small
lists a reset generator distinguishes all m squared pairs of residues.
Maximize the affordable product and select a single witness meeting
both bounds. The witness is chosen before quantifying over all lists.

## Scope and references

The [previous lower bounds](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/a1b3b43518e3854410e6395f62e6b143078d0b93/results/factor-lower) supply one unchanged Lean
module, using the model of the [partition bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/d2c9dfe7c0ddcf791a863e443396fc201974911c/results/factor-profile).
See [Moradi, Rampersad and Shallit](https://arxiv.org/abs/2512.10017v5), Section 6, Open Problem 3,
[Chrobak](https://www.sciencedirect.com/science/article/pii/0304397586901428) on unary cycles and [Deléglise, Nicolas and
Zimmermann](https://arxiv.org/abs/0803.2160), Section 1.1, on Landau's function.
Three finite lower bounds. They do not give an optimal asymptotic order for a fixed base or a construction-time estimate.

## Reproduction

Run `bash reproduce.sh` here with Bash, Git, elan, Python 3 and GNU
coreutils. Initial dependency setup needs network access. The script
checks digests, builds `FactorOrder`, replays all 13
solution modules with leanchecker and audits the three roots.
`OrderChallenge.lean` imports only Mathlib. Its three placeholders are
isolated from the solution. `Negative.txt` is a separate test input.

Three negative tests change the lcm bound, phase multiplier and square bound respectively. Each application of the original theorem to the altered type fails. These are signature checks. A different proof can establish the first strengthened claim.

`VALIDATION.json` lists the local checks. Use `comparator.json` with
the [pinned workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
for independent kernel comparisons.

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
