# Positive canonical inputs preserve the state complexity of shifted d-bonacci words

For every integer d ≥ 2 and shift s ≥ 0, consider partial output machines reading binary digits most significant first. Correctness only on words beginning with 1 and avoiding d consecutive ones has the same feasible state counts as correctness on all legal words, including padding and the empty word, with rejection of all illegal words. One may change the initial state and delete some transitions on 1 while preserving the state set, outputs and all transitions on 0. If L(k) sums the first k digit weights, n ≥ d + (d−1)k for s ≥ L(k), and n ≥ d + (d−1)(k+1) for s > L(k).

## The input convention

The word is the fixed point beginning with 0 of the substitution that sends i
to 0(i+1) for i below d−1 and sends d−1 to 0. Positions start at zero. The
weight of digit i from the right, starting with i = 0, is the length of the
i-th iterate of 0. An input w asks for the letter at value(w) + s. There is
no condition on the response to the empty word, words starting in zero, or
illegal words. Undefined transitions do not count as additional states.

## A single legal test reveals the phase

The phase a of a legal input is its trailing run of ones. For s > 0 choose
j with L(j) < s ≤ L(j+1). The difference L(j+1) − s is below the weight of
digit j. Spell it in j digits, padding if necessary, and prepend a zero.
The resulting test u of length t = j+1 is legal from every phase. For s = 0
use the empty test. In both cases value(u) + s = L(t).

Two successive letters in the substitution word always include a zero.
After t substitutions, the image of such a pair starting in a has a common
prefix of length L(t), followed by the letter (a+t) modulo d. This follows
by induction, retaining a second letter when the first image has length one.
The address calculation
in Multinacci.CanonicalPoint.locate puts the shifted query
exactly at that letter for every legal prefix. Thus the same test recovers
its phase, even if no illegal input has a prescribed output.

## The conversion

First enter the machine after a positive prefix that preserves the response
on all legal continuations. For positive s this follows from the common
response to sufficiently long suffixes after a phase reset. For s = 0 use 10.
At a state, delete its transition on 1 if the original machine's response
to the test identifies phase d−1. Keep all other transitions and outputs.
Induction on the input shows that a legal run is unaffected from the new
initial state, and that every first forbidden digit kills the run.

A machine correct on the full domain already answers positive canonical
inputs correctly. This proves equivalence at every fixed state budget n.
The strict bound transfers from the full-domain theorem. For the inclusive
bound with k > 0 use the preceding cut. For k = 0 the d phases
are distinguishable in the full-domain machine, including when s = 0.

## Reproduction

PointChallenge.lean states the problem independently. Its four placeholders are confined to the challenge. PointSolution.lean imports the proof. The following roots are compared.

- Multinacci.CanonicalPoint.complete
- Multinacci.CanonicalPoint.same_budget
- Multinacci.CanonicalPoint.full_bound
- Multinacci.CanonicalPoint.inclusive

Run `bash reproduce.sh` here with elan, Git, bash, Python 3 and GNU coreutils.
The initial download needs network access. The script verifies file hashes,
builds and replays all solution modules, compiles the challenge separately,
audits the four roots and requires a type mismatch for the altered signature.
Run the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61)
using comparator.json for independent kernel checks. VALIDATION.json records
local checks. The shell script alone does not invoke the external kernels.

## Sources and automation

The [all-input development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/799bb94c8b328742e587af421b0512d4c7c12bcc) supplies the shared definitions and bounds.
[Zixuan He, Exact minimal automata for shifted Tribonacci words](https://worldresearchstate.com/research/papers/WRS-P006010/v/1/),
Theorem 1 and Section 3, gives an exact construction for each fixed order.
The construction permits padding, includes the empty word and requires an
undefined output on every illegal word. Its separation of different phases
can use a suffix that is legal from just one of them. Our conversion
uses one test legal from every phase. Its input machine is constrained only
on positive canonical inputs. The exact state-count algorithm of He is not
part of this Lean formalization. No claim of priority is made.

OpenAI Codex developed and reviewed the mathematical arguments, Lean code
and reproduction files. A Codex review of a preliminary lower bound
suggested the common test and the conversion. DeepSeek Flash and MiMo assisted earlier investigations
and checks on the project. No model output is a proof premise. No human peer
review is claimed. The MIT license applies to the supplied project files.
External dependencies keep their own licenses.
