# Exact state counts for factor equality in a periodic sequence

For each base k >= 2 and exponent s >= 0, mark the nonnegative multiples of k^s. An explicit function of k and s gives six times the minimum number of states for comparing two factors. It is eventually quartic in s with leading coefficient 2, with separate formulas for base 2, base 3 and all larger bases. A partial deterministic comparator needs at least the stated minimum. A total deterministic comparator attains it. The three input tracks admit arbitrary common widths and leading zeros, including the empty word.

## Statement

The sequence h has h(i) = 1 exactly when k^s divides i, including i = 0.
Each letter consists of one digit of a, b and n. Read the most significant
digits first. A query is accepted if h(a+i) = h(b+i) for every 0 <= i < n.
Length zero always gives agreement. A missing transition rejects.

Let D denote the minimum comparator size. Here are the values of **6D**.

| Radix | Range | Six times the minimum |
|---|---|---|
| 2 | s >= 5 | 2s^4 + 20s^3 - 71s^2 + 61s + 12 |
| 3 | s >= 2 | 2s^4 + 26s^3 + 7s^2 - 65s + 30 |
| >= 4 | s >= 1 | 2s^4 + 26s^3 + 7s^2 - 41s + 24 |

At s = 0, D = 1. At s = 1, D = 3 in every radix. For base two and
s = 2, 3, 4 the values of D are 12, 51, 154 respectively. For example,
at k = 2 and s = 5 there are 382 states. The factor of six lets the
theorems express the result with integer polynomials.

* `MarkerExact.lower` applies to **every** correct partial deterministic machine.
* `MarkerExact.attain` constructs a total deterministic machine of the stated size.

## Proof

* `Residual` and `Split` classify the effect of every padded suffix.
  `Minimum` relates the residual count to partial and total machines.
  Every prefix admits an accepting extension. `Small` handles s = 0 and s = 1.
* `ZeroTable` and `ZeroHistory` count the two divisibility tests on
  each track at zero length. `Counting` separates the two length classes.
* `Positive` and `TraceWords` describe all answers at positive length.
  Six predicates suffice at each width. `PowerAtoms` reduces large
  widths to four. `DigitAtoms` and `NodeDigits` reduce all large bases
  to nine. `NodePath` realizes every graph path by a single query.
* `Language` groups paths by their first output table. `EdgeSet` and
  `Certified` check the exact union of possible successors. `Blocks`
  and `Rows` require an exhaustive partition into distinct labels.
  `Calculation` then counts sequences of tables, regardless of how many
  paths produce the same sequence.
* `Edges2` through `Edges9` and `Cases2` through `Cases5` supply
  finite witnesses. The kernel reduces the checks directly. `Transfer`
  proves an induction rule for polynomial vectors and `Systems` checks
  the identities in all coordinates. `Radices`, `Formula`, `Combine`
  and `ExactPower` join these proofs to the comparator definitions.

All witnesses are checked within the proof. No external enumeration or
assumption about a data generator enters the two theorems.

## Reproduction

Run `bash reproduce.sh` from this directory with Lean 4.35.0 and Lake.
Dependency and cache downloads may require network access. The script
checks the file inventory, builds `ExactPower`, replays all 45 solution
modules, checks the challenge, prints the transitive axioms and verifies
three type mismatches. `Negative.txt` changes a bound, the equality and
the period respectively. The test detects a failure of the original
term at the new type. The two placeholders in `ChallengeDraft` belong
only to the independent statement comparison. See `comparator.json`
and `VALIDATION.json` for the comparison roots and verification summary.
The mechanical workflow additionally runs independent kernels.

## Context

[The earlier periodic bounds](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/1095bb7069a5397af4f0d13ea0367c65e123e176/results/power-marker) use the same sequence.
They give a quartic order of growth. The exact counts require a new
enumeration and a proof that the counted languages are exhaustive.
The model uses the conventions of [the lower bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/a1b3b43518e3854410e6395f62e6b143078d0b93/results/factor-lower)
and [the partition bound](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/d2c9dfe7c0ddcf791a863e443396fc201974911c/results/factor-profile).
[Moradi, Rampersad and Shallit](https://arxiv.org/abs/2512.10017v5) discuss the broader
comparison problem. [Alexeev](https://arxiv.org/abs/cs/0309052) treats the single-track
divisibility problem.

## Credit and license

Ranbaixin is the project author and responsible maintainer. OpenAI Codex helped develop the arguments, formalize the proofs, check the results and prepare this package. DeepSeek Flash and MiMo assisted earlier work in the wider project. No model output is a proof premise. The project files carry the MIT license. Cited publications and dependencies retain their respective rights. No priority or external peer review is claimed.
