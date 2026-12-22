# State lower bounds for positive shifts of d-bonacci words

For d ≥ 2 and cut(k) equal to the sum of the first k positional weights, shift s > cut(k) of the d-bonacci word requires at least d+(d-1)(k+1) states. This also holds when 2^k ≤ s. At d=2 the latter gives k+3. The forbidden run consists of d ones. Numerals are binary, most significant digit first. The empty word and leading zeros are allowed. Inputs with a forbidden run of ones have undefined output. Counts exclude any rejecting sink.

The d=3 specialization overlaps the Tribonacci bound.

## What to check

The file MultiChallenge.lean gives the definitions and independent statements. Only the challenge uses proof placeholders. The development rooted at MultiSolution.lean proves the following declarations.

- Multinacci.logarithmic
- Multinacci.lower
- Multinacci.fibonacci

Run `bash reproduce.sh` in this directory on a system with Git, elan, bash, Python 3 and GNU coreutils. The first dependency fetch needs network access. The script checks the files, builds the solution, replays its root, checks the challenge separately and audits axioms. For independent comparison with the Lean, con-ron and NanoDa kernels, use the [Palomar full workflow](https://github.com/PalomarRegistry/PalomarSubmission/tree/44e9b92236abf993fa0e97c7d01046bd661a8d61) with the included comparator.json. The shell script alone does not run those external kernels.

[Source development](https://github.com/Ranbaixin/tribonacci-shift-complexity/tree/799bb94c8b328742e587af421b0512d4c7c12bcc). The standalone challenge, metadata and reproducibility files may differ from the source tree. Consult VALIDATION.json for the scope of the deterministic checks.

The public description by He (DOI 10.5281/zenodo.25035456) describes exact minimization for shifted Tribonacci words. The extent of overlap with the full work remains unresolved. No claim of priority is made.

## Production and review

OpenAI Codex assisted with mathematical development, Lean implementation, testing and writing. DeepSeek Flash and Xiaomi MiMo models supported earlier mathematical investigations and checks across the project. The present review used separate Codex sessions and local deterministic verification. No model response is a proof premise. No human peer review is claimed.
