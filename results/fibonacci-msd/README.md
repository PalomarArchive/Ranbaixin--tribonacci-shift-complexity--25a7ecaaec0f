# Common suffixes and the exact state complexity of Fibonacci shifts

A Lean 4 development of [Conjecture 6.4 and the regularity question, Section 8](https://lean.up.railway.app/papers/fib-shift-msd-v1.pdf). The interval approach builds on [Moradi, Popoli, Shallit and Vukusic](https://arxiv.org/abs/2603.18858v1).

## What the statements count

* FibShift.exact_msd gives the least number of states for every shift s at least 2. Write k for the index of the largest Fibonacci number at most s, less one. Add to k the least index in the Zeckendorf representation of F(k+2)−1−s, taking k when that difference is zero.
* FibShift.small_msd proves the two exceptions. Shift zero takes two states and shift one takes three.
* FibShift.fibonacci_regular supplies two fixed ten-by-ten nonnegative integer matrices, an initial column and a final row. Their product on each legal padded representation of the shift gives the minimum above. No minimality of ten is claimed.
* FibShift.exact_domain proves that the minimum for every shift is unchanged if the run has to be undefined on every illegal word. This includes both exceptional shifts.
* FibShift.morphic_word proves the length and every digit of each finite iterate of zero under the Fibonacci substitution. The limit therefore agrees with the Zeckendorf definition.

The digits of an input are stored units first. A run processes the tail before the head and therefore reads most significant digit first. All binary lists with no adjacent ones are valid, including the empty list and leading-zero paddings. A partial machine must have a defined run and the specified output on each such list. The value is the sum with weights starting at F(2) on the right. The output for position i is the final Zeckendorf digit of i+s. Each least-element statement supplies a witness and a lower bound against every machine. No transition at an invalid continuation is used to separate two prefixes.

## Proof map

Digits and Rotation establish the integer expansions, the two phases of the rotation and the inverse of a cut. Separation and Lower propagate distinctions through common legal continuations. Reach and Minimal prove reachability of the interval ranks and the least-state characterization. Count, Jump and Formula count the union of the two inverse orbits by induction on the padded deficit. Conjecture connects this representation to Nat.zeckendorf. Small handles the exceptional values. Parity, Counters and Linear give the matrix representation. Solution states all five results using the same definitions as the independent Challenge.

## Replay

Run `bash reproduce.sh` in this directory with elan, Git, bash, GNU coreutils, Python 3, and network access to obtain the fixed dependencies. The script checks SHA256SUMS, compiles the solution, replays the project modules using leanchecker, checks the statement template, audits the five roots and requires a deliberately invalid application of the first theorem to fail. The template Challenge has five proof holes by design and is never imported by the proofs. The separate negative input is outside both import closures.

For a comparison including the external kernels, use comparator.json with the [pinned full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61). VALIDATION.json records the scope of local verification. Finite experiments are supplementary and supply no Lean assumptions.

## Attribution

Project maintainer and author under the project authorization is Ranbaixin. OpenAI Codex assisted with the mathematics, Lean proofs, independent test programs, literature comparison and editing. Historical DeepSeek and MiMo exploration in the wider project is disclosed for context. No generated assertion is trusted as an axiom. The original proof code is MIT licensed. Third-party works and dependencies retain their own rights. No priority or peer-review claim is made.
