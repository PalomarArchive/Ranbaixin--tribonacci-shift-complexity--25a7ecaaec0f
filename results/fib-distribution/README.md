# The distribution of state counts for shifts of the Fibonacci word

A legal Zeckendorf word has no adjacent ones. Its rightmost place has weight
F(2) = 1, with F(0) = 0 and F(1) = 1. For a shift s, a partial output machine
must give the last Zeckendorf digit of i+s on every legal input for the
position i. Leading zeros and the empty word are allowed. Lean stores the
units first and reads the list from the other end. The behavior on illegal
inputs is unrestricted.

## Six results

Write N(s) for the minimum size of such a machine. For k >= 2 take all
shifts from F(k+1) through F(k+2)-1. In the namespace `FibShift.Distribution`,

* `bounds` gives k+2 <= N(s) <= 2k throughout the block.
* `endpoints` proves that the minimum occurs and that the last shift attains 2k.
* `last_iff` proves that this last shift is the unique maximizer.
* `tail` counts F(k-j+2) shifts with N(s) >= k+j for 2 <= j <= k.
* `frequency` counts F(k-j) shifts with N(s) = k+j for 2 <= j < k.
* `total` gives sum N(s) + 2 = (k+2)F(k) + F(k+1) over the block.

For example, the k = 2 block consists only of shift two, with four states.
Here the frequency range is empty and the tail at j = 2 has size one.

## Proof and sources

The fifteen modules through `Solution` reproduce the
[earlier exact minimum](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd). The new module `Distribution`
uses the deficit F(k+2)-1-s. A tail condition at j means the deficit
can be written with indices j through k-1, allowing the zero word.
Moving those digits down to index two gives a bijection with the integers
from zero through F(k-j+2)-1. Adjacent tails give the frequencies, and
summing tails gives the total.

[Korea Superintelligence Labs, Remark 6.7](https://lean.up.railway.app/papers/fib-shift-msd-v1.pdf) reports empirical
frequencies and an average excess for shifts from two through 20000.
The proved identities apply to complete blocks. [Martin Griffiths, Fixed-Term
Zeckendorf Representations, Lemma 3.1 (2014)](https://fq.math.ca/Papers1/52-4/Griffiths4292014.pdf#page=2) gives a
related enumeration for a fixed least summand. The [interval approach
of Moradi, Popoli, Shallit and Vukusic](https://arxiv.org/abs/2603.18858v1) is background for
the earlier minimum. The six targets do not include a limiting distribution.

## Reproduction

Run `bash reproduce.sh` in this directory with Bash, Git, elan, Python 3
and GNU coreutils. The initial setup needs network access to fetch the
pinned dependencies. The script checks file digests, builds
`Distribution`, replays all 16 solution modules with leanchecker and
audits the theorem roots. The independent `DistributionChallenge.lean`
imports only Mathlib. Its 6 placeholders are excluded from the solution.
`Negative.txt` is separate from both import closures.

The negative test changes F(k-j) to F(k-j+1) in the frequency and adds one instead of two to the sum in the total. Both proof applications fail the type check.

`VALIDATION.json` records the local proof checks. Use `comparator.json`
with the [pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
to repeat the external kernel comparisons.

## Assistance and licensing

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
