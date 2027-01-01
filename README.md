# Two spectral Moore problems in Lean

The [square-root bound and exact intervals](SharpRoot.md) concern Problem 5.1 of Cioabă, Koolen, Nozaki and Vermette. See [the gap at Moore order](MooreGap.md) for Problem 5.4. The [smaller cases](SharpSmall.md) include additional written arguments outside the formal verification. Each note links to its sources. Priority has yet to be independently established.

## Reproduction

From this directory, with Git and Elan installed, run

```sh
lake exe cache get
lake build
lake env lean Audit.lean
```

The dependency manifest pins Lean Pool and Mathlib. The first command retrieves Mathlib's build cache. Compare the last command's output with [Axioms.txt](Axioms.txt). The audit permits only propositional extensionality, classical choice and quotient soundness.

* [SpectralMaximum.lean](SpectralMaximum.lean) proves the maximum for every prime power at least nine, with [an upper bound](SharpMoore.lean) valid for all degrees at least nine.
* [SpectralInterval.lean](SpectralInterval.lean) proves the interval result including the jump in degree 17. The upper bound for the strict cutoff is in [SharpBelow.lean](SharpBelow.lean).
* [MooreGap.lean](MooreGap.lean) proves the order dichotomy, including the degree 57 application.

All spectral bounds are expressed using the adjacency eigenvectors perpendicular to the constants. The lower bounds construct finite connected regular simple graphs.
* [SharpCompletion.lean](SharpCompletion.lean) constructs the design of an affine plane from each extremal graph. [SharpClasses.lean](SharpClasses.lean) gives divisibility restrictions on near-extremal orders.
* [SharpSpectrum.lean](SharpSpectrum.lean) restricts all squared adjacency eigenvalues at these orders. The [small-degree checks](experiments/SmallCheck.py) use rational intervals in Python and are separate from the proofs in Lean.

## Follow-up: exact closed-interval maxima for 64 specified degrees

The [ClosedMoore proof](ClosedMoore/README.md) gives the exact value 2(k(k-1)+1) for the entire interval sqrt(k-1) <= theta <= sqrt(k) for each of the [64 verified degrees](ClosedMoore/VerifiedMaxima.csv), and characterizes every maximizer as a projective-plane incidence graph of order k-1. In particular, k=30 has maximum 1742. Three symbolic sufficient conditions broaden the method without claiming all degrees or infinitely many qualifying primes.

See [SharpMoore.General.verified_maxima](ClosedMoore/Maxima.lean), the [recorded kernel replay](ClosedMoore/Replay.txt) and [axiom audit](ClosedMoore/Axioms.txt). The replay covers 1,226 local logical declarations, with 429 axiom checks. This AI-assisted extension preserves the prior proof and does not claim historical priority.

The separate [arithmetic survey](MooreSurvey/README.md) records 319,404 independently checked modular exclusions across 18,590 qualifying degrees through one million. Its full table has not been checked in Lean, and overlaps the formal table. Missing degrees are inconclusive.

## Further follow-up: exact maxima for 18,952 specified degrees

The [SpectralMoore proof package](SpectralMoore/README.md) now formally checks every one of the 18,590 earlier survey successes, 354 additional qualifying degrees through one million, and eight degrees beyond that range. The [combined theorem](SpectralMoore/ArchiveProof/Combined.lean), `MooreArithmetic.Combined.exact_maxima`, proves the full closed-interval formula and `all_maximizers` characterizes the equality graphs. The [degree table](SpectralMoore/Degrees.csv) has 18,952 distinct rows.

The [proof guide](SpectralMoore/Proof.md) describes strengthened arithmetic criteria and an unconditional asymptotic result: `MooreArithmetic.uniform_excess` proves that along a strictly increasing sequence of degrees the excess over the projective-plane order is o(k/log k), uniformly for thresholds in the interval. This does not prove exact equality for infinitely many degrees or resolve the general problem.

The bundled evidence records 204 local library modules replayed by the Lean kernel (14,603 logical declarations), with six compiler-only helpers skipped and 657 distinct axiom checks (standard Lean axioms only). The package uses Lean 4.36.0 and pinned dependencies and includes the reproduction instructions. The classification of the full population of eligible smaller degrees is external, and absence from the verified table is inconclusive. No historical priority claim is intended. This is AI-assisted research. Earlier public artifacts are preserved; the archived Status.md is the report from before this update.

## Density and infinite families of exact maxima

The [WholeMoore proof package](WholeMoore/README.md) advances the spectral Moore problem from a finite catalogue to genuine asymptotic theorems. Let q be prime, k=q+1, P=2(q^2+q+1), U=2k^2, and v(k,b) the maximum order of a connected simple k-regular graph with second adjacency eigenvalue at most b.

* `MooreDensity.infinite_exact` and `MooreDensity.lower_density` ([Endpoint.lean](WholeMoore/Endpoint.lean)) establish the exact value P throughout sqrt(q) <= b <= sqrt(q+1) for infinitely many primes q and a lower relative density of at least 1/2 among primes. The equality graphs are projective-plane incidence graphs.
* `MooreDensity.dichotomy_density_gt` ([DichotomyDensity.lean](WholeMoore/DichotomyDensity.lean)) gives lower relative density greater than 87% among prime predecessors for a two-value classification: P below the upper endpoint and, at the upper endpoint, U if an affine plane of order k exists, otherwise P. `MooreDensity.three_density` ([ListDensity.lean](WholeMoore/ListDensity.lean)) restricts the endpoint to P, P+16 or U on lower relative density greater than 94%; no attainment of the middle value is asserted.
* For arbitrary integer degrees, `MooreDensity.DetBox.Wide.whole_classes`, `whole_two`, and `whole_zero_one_real` ([WholeClasses.lean](WholeMoore/WholeClasses.lean)) give density-zero exceptional sets for the stated order classifications, not an unconditional formula for all degrees. `MooreDensity.DetBox.own_gap` and `varying_gap` ([LogFree.lean](WholeMoore/LogFree.lean)) bound density of positive small gaps from the upper bound.

The included archive evidence records a separate clean Lean 4.36.0 kernel replay of 246 modules and 4,026 logical declarations, with zero skips, and 949 named-declaration axiom checks allowing only standard Lean axioms. See [replay](WholeMoore/Replay.txt), [audit](WholeMoore/Axioms.txt), and [reproduction directions](WholeMoore/README.md). A fresh archive checksum and recorded-audit check passed before this publication; no new full Lean run was made. These results leave the all-degree problem open, and the classification of prime predecessors does not imply the same relative density among all integer degrees. AI-assisted research; no priority claim. Previous proof packages are unchanged.