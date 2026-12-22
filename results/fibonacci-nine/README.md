# Nine coordinates for the zero-extended state complexity of Fibonacci shifts

There are two different inputs in this problem. A partial output machine reads a
**position** and returns a letter of the shifted Fibonacci word. A linear
representation reads a **shift** and returns the smallest number of states such
a machine can have. All input is binary, most significant digit first.

For a position represented by a string avoiding 11, the machine must produce
the last Zeckendorf digit at the sum of the position and the shift. It may
behave arbitrarily at invalid positions. Leading zeros and the empty word are
allowed. For shifts, a string avoiding 11 encodes the integer with weights
1, 2, 3, 5, ... from the right. A shift string containing 11 is assigned
the number zero. In particular the value at the empty word is two.

**Theorem.** The least dimension of a linear representation of this series
by two square matrices, an initial column and a final row over the nonnegative
integers is nine. This is a dimension of the series of minima, distinct from
the state count of any one machine. The lower bound uses the zero-extension
rule. It does not apply when only legal shift strings have prescribed values.

## Proof

Use the already proved counters of the [Fibonacci shift project](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/39effc94c79cf8218fb2514ee0cf3827a934e4cc/results/fibonacci-msd).
The ten-coordinate construction there specifies values on legal shifts.
We compress its relevant data while also making every illegal shift evaluate
to zero. We use a column (z,l,e,o,r,x,y,u,v), initially the first unit vector.
On a zero replace it by

    (z, 0, o, e+r+l, 0, x+o+e+u+r+2l, 3e+v+r+2l, 0, 0).

On a one use

    (0, z, 0, 0, o+e, 0, 0, x+o+e, y+o+2e).

The output is 2z+3l+2e+x+y+u+v. For legal strings the first five
coordinates indicate zero, one, or for values at least two, respectively a
positive even, odd or empty final run of zeros. In the earlier counters,
write P and Q for the two orbit sizes and N for the state count.
On e the old data satisfy P = Q and N = Q+2. The new x stores Q on e
and o. On o the difference N−Q is y. On r the pair (u,v) is (Q,N−Q).
All unused entries vanish. For example, a zero on o gives equal orbit
sizes Q+1 and output Q+3. On r the same digit increments Q by one and
N by two, so the new difference is v+1. The equations for all cases,
including initialization, are verified by the invariant Track in
ZeroDigits.lean. A second consecutive one sends the column to zero,
which stays zero.

For the converse, consider the Hankel matrix of responses to prefix
followed by suffix. Use these lists in reading order, with eps empty.

    prefixes   eps  1    10010  100  10101  1000  1001  1010  10001
    suffixes   eps  010  0      01   00     1001  100   001   101

The 81 responses are evaluated in Hankel.lean. Their matrix has an explicit
right inverse modulo two. For any representation of dimension m, map each
binary coefficient vector of length nine to the corresponding combination
of its nine prefix columns modulo two. Equal combinations give equal
combined responses on every suffix by linearity. Multiplying the nine
responses by the right inverse recovers the coefficient vector. Therefore
2⁹ ≤ 2ᵐ. The proof covers dimension zero and uses only natural-number
matrices in the original problem. Neither finite data nor the inverse
are accepted on trust.

## Context

- [Korea Superintelligence Labs, v1](https://lean.up.railway.app/papers/fib-shift-msd-v1.pdf),
  Definition 2.1 and Section 8, Question 3. The question asks for regularity.
  The sharp dimension is a further problem.
- [Du, Mousavi, Schaeffer and Shallit](https://cs.uwaterloo.ca/~shallit/Papers/part3.pdf),
  page 2, describes the zero-extension convention for Fibonacci regularity.
- [Moradi, Popoli, Shallit and Vukusic](https://arxiv.org/abs/2603.18858v1),
  Section 4, gives background on the state complexity of individual shifts.

The formal statement uses units-first lists. It processes the tail before
the head. Thus concatenation in the Hankel test is written as the stored
suffix followed by the stored prefix. No assertion of priority is made.

## Reproduction

HankelChallenge.lean imports only Mathlib and reserves the sole comparison target
FibShift.ZeroExtension.minimal_dimension. Its placeholder is excluded from the solution. The solution imports
the earlier proof modules and proves the minimum, including attainability.

Run `bash reproduce.sh` with bash, elan, Git, Python 3 and GNU coreutils.
The first build retrieves the pinned dependencies. The script checks file
hashes, builds and replays the seventeen solution modules, compiles the
challenge separately, audits the root and checks that the dimension-eight
signature is rejected. VALIDATION.json records the independent kernel
results. To rerun those, use comparator.json with the [full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61).

## Assistance and licensing

OpenAI Codex assisted in deriving the recurrence, finding and checking the
finite Hankel witness, writing the Lean proof, reviewing it in separate
sessions and preparing the distribution. DeepSeek Flash and MiMo contributed
to earlier work in the wider project. No language model is trusted by the
proof. No external peer review is claimed. The supplied project files are
MIT licensed. Dependencies retain their own licenses.
