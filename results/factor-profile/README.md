# A partition bound for factor equality in automatic sequences

The Lean theorem FactorBound.factor_upper addresses the upper bound in [Moradi, Rampersad and Shallit, Section 6, Problem 3](https://arxiv.org/abs/2512.10017v5). The input is any deterministic m-state generator of a sequence in base k at least two. The conclusion supplies a total machine with m^4 (2m)^(8m) states. It compares equal-length factors on three synchronized tracks read most significant digit first. Initial zero padding and length zero are included. The bound need not be attained. The separate periodic-family estimates in the paper are outside this formalization.

## Proof map

Input identifies states with identical continuation outputs, avoiding a zero-loop assumption. Profile keeps four boundary states and a partition for each of four carry pairs. Equality along an entire collection of edges is preserved exactly by its partition. CarryStep divides a new offset into a whole block index and the appended digit, and handles the last partial block from the boundary values. Solution uses one representative query per realized profile, proving correctness by induction on all input columns.

Run `bash reproduce.sh` with Git, elan, Python 3, GNU coreutils and a network connection to obtain the pinned dependencies. The script checks the manifest, builds and replays the modules, checks the independent challenge, audits axioms and tests an invalid application with a weaker base assumption. Challenge alone has a placeholder. The negative input is excluded from both import closures. For external kernel comparison use comparator.json with the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). See VALIDATION.json for the local proof checks. No experimental result is used as a premise.

Ranbaixin is the project author and responsible maintainer. OpenAI Codex assisted with the derivation, Lean implementation, tests, literature comparison and manuscript. The wider project used DeepSeek and MiMo historically. The proof code is MIT licensed, with third-party rights retained by their respective holders. No priority, registration or peer review is claimed.

The bound has logarithm of order m log m. The comparison with the previous quadratic exponent is asymptotic. At m = 2 both displayed bounds equal 2^36.
