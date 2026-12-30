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
