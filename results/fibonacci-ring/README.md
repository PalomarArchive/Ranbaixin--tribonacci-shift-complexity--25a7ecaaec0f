# Linear dimensions six and nine for Fibonacci shifts

For a legal shift word, the series counts the fewest states of a partial
output automaton generating the shifted Fibonacci word on all legal position
words. A legal binary word has no adjacent ones. Leading zeros and the empty
word are allowed. Lists in Lean store units first and the machine reads the
most significant digit first. No condition is imposed on illegal positions.

The dimension refers to the size of a matrix representation of this
state-count function. The automata for individual shifts can have many
more states. With unrestricted values at illegal shifts the minimum
linear dimension is six over the nonnegative integers. If the natural state
counts are cast to a nontrivial commutative ring, the minimum dimension
is six with unrestricted values at illegal shifts and nine with zero values
at all such shifts. There is no claim of a uniform minimum over all semirings.

## Proof

The first seventeen modules reproduce the state count and the construction
with zero output at illegal shifts. LegalDigits and LegalRank prove the
six-dimensional result over the nonnegative integers. In particular, all
36 sampled concatenations in the six-dimensional lower bound are legal.
HankelInverse verifies integer right inverses of the two sample matrices.
OverRing maps the constructions to the chosen ring and recovers the input
coefficients of every linear combination of sampled prefix vectors. An
injective linear map between free modules gives the lower bound even
in positive characteristic and for rings with zero divisors.

## Reproduction

Run `bash reproduce.sh` with bash, elan, Git, Python 3 and GNU coreutils.
The first build retrieves pinned dependencies. The script checks hashes,
builds and replays all 21 solution modules, audits the three theorem roots
and checks three incorrect dimension signatures. OverChallenge.lean imports
only Mathlib and states the comparison targets independently. Its three
placeholders are excluded from the solution.

The roots are `FibShift.LegalSeries.minimal_dimension`,
`FibShift.Over.minimal_zero` and `FibShift.Over.minimal_legal`.
VALIDATION.json records the local checks. Use comparator.json with
[the pinned comparison workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
to repeat the external kernel comparisons. The scripts and finite
calculations are not axioms of the proofs.

## Assistance and licensing

OpenAI Codex helped derive, formalize and check the arguments, find
the finite samples and prepare the files. DeepSeek Flash and MiMo assisted
earlier work in the wider project. No external peer review is claimed.
The supplied project files use the MIT license. Dependencies retain
their own licenses. The related earlier developments and mathematical
references are listed in formalization.yaml.
