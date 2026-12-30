# Spectral Moore maxima for 18,952 distinct degrees

For every degree in [Degrees.csv](Degrees.csv), the maximum order of a finite, connected, simple, \(k\)-regular graph with second largest adjacency eigenvalue at most \(\theta\) is
\[
 v(k,\theta)=2(k(k-1)+1),\qquad \sqrt{k-1}\le\theta\le\sqrt{k}.
\]
The maximizing graphs are exactly incidence graphs of projective planes of order \(k-1\). This allows different planes of the same order. The eigenvalue is counted with multiplicity and is bounded from above, with no absolute value.

The source question is [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1, p. 1522](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). It asks for the upper endpoint at every degree \(k\ge3\). See also [Problem 2.1 in the later Moore polygon paper](https://arxiv.org/pdf/2512.09680#page=3) and [Gupta's closing discussion](https://arxiv.org/pdf/2611.00591#page=15). The present results leave the general problem open. They do not establish historical priority.

## Reading the proof

Start with [Combined.lean](ArchiveProof/Combined.lean) in namespace `MooreArithmetic.Combined`. The theorems `covered_count`, `exact_maxima`, `endpoints` and `all_maximizers` give the count without repetition, the closed interval, the endpoint and the classification. The definition of `sortedOrders` in [Maxima.lean](StructuralMoore/Maxima.lean) uses index one of Mathlib's descending Hermitian eigenvalue list.

| Degree set | Count | Status |
|---|---:|---|
| Original survey successes through one million | 18,590 | Rechecked inside Lean with the new verifier |
| Additional successes through one million | 354 | Rechecked twice in Lean with different certificate encodings |
| Degrees beyond one million | 8 | Direct Lean proofs at \(2^r+1\) for \(r=31,35,43,49,61,67,73,79\) |
| Union | **18,952** | Lean proves the length and absence of duplicates |

The [core result](StructuralMoore/Overview.lean) covers 422 degrees. It combines the earlier 64, the 354 additions and the four new large exponents 35, 49, 67 and 73. The full survey overlaps the core. The final union uses the 18,944 small degrees and only the eight large ones.

[Proof.md](Proof.md) explains the integral matrix argument, odd valuations, unit tests, binary systems and general families. [ExcessLimit.lean](StructuralMoore/ExcessLimit.lean) proves an unconditional result beyond finite lists. There are strictly increasing degrees \(k_i\) such that for every sequence of thresholds in the respective intervals,
\[
 (v(k_i,\theta_i)-2(k_i(k_i-1)+1))\log(k_i)/k_i\longrightarrow0.
\]
This does not prove exact equality on an infinite family.

## What Lean checks

The graph reduction and plane construction come from [the pinned public snapshot](https://github.com/Fierthraix/spectral-moore-bounds/tree/98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd/ClosedMoore). The 70 original library modules are included unchanged. This local extension preserves the upstream license and original proof. The public snapshot already included the numerical survey and discussed valuation arguments. A change in formal coverage is distinct from a claim of discovery.

For each of the 18,944 degrees, the extended checker proves that \(k-1\) is a prime power and that the supplied class sizes cover every divisor \(1<a\le k\) of \(k(k-1)\). It verifies each exclusion against necessary conditions for a larger graph. The full input has 330,860 rows. The 319,404 original rows are from the pinned [MooreSurvey](https://github.com/Fierthraix/spectral-moore-bounds/tree/98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd/MooreSurvey). The 11,456 additional rows include 132 using the unit tests. The proof is independent of the correctness of the Python translator. Any decoded input must satisfy the Lean verifier.

[Compact.lean](ArchiveProof/Compact.lean) decodes a natural number per witness. From the right, one digit encodes the rule, one each encodes the class and multiplier exponents, six encode the prime, and the rest encode the class size. The Lean checker recomputes the remaining data. [FastCoverage.lean](ArchiveProof/FastCoverage.lean) proves a faster primality test using a gcd with \(1000!\) on the relevant range. [FastRows.lean](ArchiveProof/FastRows.lean) splits large powers at exponent 1024 before reduction. The 74 panels each prove 256 degrees, combining short segments with explicit interval bounds. [SurveyList.lean](ArchiveProof/SurveyList.lean) joins the disjoint ranges.

**External scope.** Python independently enumerates 78,725 eligible degrees from 17 through one million and 1,938,409 candidate pairs. The count of 59,781 inconclusive degrees, attribution to particular test suites, the CSV metadata and correspondence with the earlier archived table are external computations. The Lean statements prove the listed successes. They make no negative claim about a degree missing from the list. An unexcluded candidate need not be realizable.

## Reproduction

Use Python 3.10 or newer and the pinned Lean 4.36.0 toolchain. All Python scripts use the standard library. Run the following from the extracted directory on Linux or WSL.

```sh
python3 -B verify.py --full-scan
```

This verifies the stored evidence, file hashes, generated sources and independent arithmetic. The optional full scan repeats the external population counts. For a fresh build and kernel replay, start in a clean extraction with the pinned dependencies available. These commands assume elan, Lake and the normal Mathlib cache workflow.

```sh
cd StructuralMoore
export LEAN_NUM_THREADS=2
lake exe cache get
python3 -B verify.py --rebuild
python3 -B recheck_kernel.py
lake env python3 -B ../ArchiveProof/rebuild.py
```

The last command builds the extension sequentially, audits public theorem dependencies, and replays both layers. Optional `--parallel` uses two concurrent panel builds, each with two Lean threads. Run `--replay-only` after building to repeat just the audits and replays. No compiled modules are distributed.

The recorded run used pinned, preinstalled Lean Pool and Mathlib dependencies read-only. Local modules were built into empty output paths with direct Lean invocations, warnings as errors and at most two threads per invocation. The survey replay ran alongside compilation, waiting for each completed module. The distributed script runs the same checks after compilation. Lean Pool is pinned to `fe4ae180880786344abaeff253be34ce33a7915b` and Mathlib to `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

The kernel first replays the core against external Mathlib imports. A second pass imports only the already replayed Maxima and UnitTests modules plus Mathlib dependencies and replays the expanded verifier, 74 panels and the survey theorem. The last pass imports the two checked components and replays Combined. All three reject project axioms and check that the replayed types agree with the compiled types. The six skipped entries are compiler-generated recursion and constructor-index helpers. Their names are in the logs. None is a logical theorem. Across the three audits, 657 named declarations use at most `propext`, `Classical.choice` and `Quot.sound`. There are no admissions or native decision shortcuts.

The source and evidence are split between [StructuralMoore](StructuralMoore) and [ArchiveProof](ArchiveProof). The replay logs are [core](StructuralMoore/Replay.txt), [survey](ArchiveProof/Replay.txt) and [combined](ArchiveProof/CombinedReplay.txt). The corresponding axiom reports are [core](StructuralMoore/Axioms.txt), [survey](ArchiveProof/Axioms.txt) and [combined](ArchiveProof/CombinedAxioms.txt).

