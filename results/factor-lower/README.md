# Lower bounds for comparing factors of automatic sequences

Three tracks encode two positions a and b and a length n. A comparator
accepts exactly when the n consecutive outputs beginning at a agree
with those beginning at b. The empty input represents three zeros, and
length zero always gives equality. Digits arrive most significant first
on synchronized tracks with leading zeros allowed. The generators have
binary output. A missing transition of a deterministic comparator rejects.

## Two results

* `FactorBound.factorial_lower` takes t >= 2. In base 1+t+t*t! there is a
  generator with 2t+2 states for which every correct comparator needs at
  least t! states. One digit selects a block encoding a permutation.
  A suffix of zero columns selects phases on cycles of lengths t and t+1,
  testing a specified entry of that permutation. This base grows with t.
* `FactorBound.binary_lower` fixes base two. For t pairwise coprime lengths
  p(i) >= 2 there is a generator with exactly `sum_i p(i) + t + 3` states
  forcing at least `product_i p(i)` comparator states. Besides the cycles
  there are t selectors, the initial state, one fork and a zero sink.
  The last selector sends digit one to the sink. For t = 0 the product
  is one.

Starting from the three words 10, 11 and 01, append r zero columns.
For r >= t the second factor is all zero. The first visits all selector
branches. With i counted from zero, cycle i is entered at phase -(i+1)
and counts down, so the factors agree precisely when no p(i) divides r.
The Chinese remainder theorem gives a separate prefix for each vector
of phases. In both proofs every counted prefix has an accepting extension.
Consequently omitting the rejecting dead state does not lower the bound.

## Scope and sources

[Moradi, Rampersad and Shallit, Section 6, Open Problem 3](https://arxiv.org/abs/2512.10017v5)
ask for the state complexity of factor comparison. The [earlier upper
bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/d2c9dfe7c0ddcf791a863e443396fc201974911c/results/factor-profile) supplies the common input definitions. These lower
bounds are proved separately. [Marek Chrobak's work on unary
automata](https://www.sciencedirect.com/science/article/pii/0304397586901428) gives background on using several cycle lengths.
The factorial estimate applies across bases. The binary result leaves
the optimal fixed-base order open. Neither theorem asserts a minimum
generator size or a bound on construction time.

## Reproduction

Run `bash reproduce.sh` in this directory with Bash, Git, elan, Python 3
and GNU coreutils. The initial setup needs network access to fetch the
pinned dependencies. The script checks file digests, builds
`LowerSolution`, replays all 8 solution modules with leanchecker and
audits the theorem roots. The independent `LowerChallenge.lean`
imports only Mathlib. Its 2 placeholders are excluded from the solution.
`Negative.txt` is separate from both import closures.

The negative test increases each lower bound by one. Both proof applications fail the type check.

`VALIDATION.json` records the local proof checks. Use `comparator.json`
with the [pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
to repeat the external kernel comparisons.

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
