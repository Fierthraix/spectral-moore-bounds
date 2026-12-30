# Exact spectral Moore maxima for 64 degrees

Let v(k,θ) be the largest order of a finite, connected, simple k-regular graph whose second largest adjacency eigenvalue is at most θ. Count eigenvalues with multiplicity in descending order. For every k in [the verified table](VerifiedMaxima.csv), the answer is

**v(k,θ) = 2(k(k−1)+1) throughout √(k−1) ≤ θ ≤ √k.**

In particular, **v(30,√30) = 1,742**. All maximizers in these intervals are incidence graphs of projective planes of order k−1. The proofs do not assume that the projective plane is unique or coordinatizable. They prove an exact second eigenvalue of √(k−1) for every such incidence graph.

This answers individual cases of [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14), restated in [Cioabă, Gupta, Nozaki and Xiang, Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3). The question for arbitrary k remains open in this work. See [Gupta, §8](https://arxiv.org/pdf/2611.00591#page=15) for context. Historical priority is unverified.

## What to inspect

1. [Maxima.lean](Maxima.lean) gives a direct statement using `Matrix.IsHermitian.eigenvalues₀`, entry 1 in Mathlib's zero-indexed list. In the namespace `SharpMoore.General`, `count_verified` proves the list contains 64 distinct degrees. `verified_maxima` proves the full closed intervals, and `verified_endpoints` specializes to √k. Each `IsGreatest` assertion includes a witness and a universal upper bound. The eigenvalue bound is one-sided. See [SecondOrdered.lean](SecondOrdered.lean) for the proof of equivalence with the orthogonal-complement formulation.
2. [GeneralRigidity.lean](GeneralRigidity.lean) constructs Mathlib's projective plane structure on the two parts of an equality graph for every k ≥ 17. [PlaneSpectrum.lean](PlaneSpectrum.lean) proves connectivity and the converse spectral bound from the incidence axioms. The combined statement is `equality_iff`. [EigenJump.lean](EigenJump.lean) proves that above 2k(k−1) vertices and under the √k cutoff only two values of λ₂ are possible. See [the degree-30 guide](Degree30.md) for both the general argument and the detailed calculation at k = 30.
3. The 58 degrees through 2,048 use 572 modular witnesses. [ClosedIntervals.lean](ClosedIntervals.lean) assembles the list. [Certificates.csv](Certificates.csv) records the class sizes, moduli and nonsquare residues. The corresponding Lean files prove exhaustiveness, each contradiction and the prime-power hypotheses. For k = 30 the project provides three routes to the same exact value, via the specialized matrices, the general tests and a symbolic prime criterion.
4. Six more instances have k = 2^r + 1 with r equal to 13, 19, 31, 43, 61 and 79. The case r = 7 already occurs in the table through 2,048. The large instances use Lucas primality certificates verified in Lean. The powers-of-two notation in [VerifiedMaxima.csv](VerifiedMaxima.csv) uses r to denote the exponent of k−1. For the largest case the maximum is 730750818665451459101843625283961124457140977666. The construction uses a finite field and does not enumerate the vertices.

## Why the arithmetic settles the upper bound

Set K = k(k−1). If a larger graph exists, [GeneralObstruction.lean](GeneralObstruction.lean) proves it has order 2(K+a) with a divisor a of K, 2 ≤ a ≤ k. Each side of the bipartition has b = K/a+1 classes of size a. Two distinct points in the same class have no common line and any two from different classes have exactly one. The analogous property holds on the other side.

The incidence matrix N has group sum matrices S,T. The quotient Q is an integer matrix with QᵀQ = (k−a)I + aJ. Its determinant squared is (k−a)^(b−1) k². The corresponding square for N includes the further factor k^(K+a−b). Two other tests use rank after appending group rows, and the same method on Q with a single appended row gives the last test. [TestsOnly.lean](TestsOnly.lean) lists the exact hypotheses, including parity, prime divisibility and exceptional zero residues. [GeneralResidue.lean](GeneralResidue.lean) proves the implications. See [ResidueNotes.md](ResidueNotes.md) and [DegreeScan.md](DegreeScan.md) for details.

A single nonsquare residue contradicts the existence of that class size. Once all larger candidates are excluded, [Certify.lean](Certify.lean) gives the exact result with the lower example from [SpectralInterval.lean](SpectralInterval.lean). The example is the incidence graph over the field with k−1 elements.

## Three symbolic criteria

Each condition suffices for the entire interval. These statements do not assert an infinitude of qualifying primes.

* [Paired.lean](Paired.lean) treats k = 2p when p ≥ 9 and 2p−1 are prime, p ≡ 3 modulo 8 and 2p−2 is nonsquare.
* [PairFinal.lean](PairFinal.lean) treats k = 2pr when p < r are primes congruent to 3 and 5 modulo 8 respectively and k−1 is prime. [PairEven.lean](PairEven.lean) uses the rational quotient determinant. [PairMixed.lean](PairMixed.lean) uses quadratic reciprocity to exclude the two odd prime class sizes.
* [OddExtra.lean](OddExtra.lean) treats k = 2^r+1 = 3p for p prime, r ≥ 7, r ≡ 1 modulo 6, r ≢ 1 modulo 889. [OddFamily.lean](OddFamily.lean) first handles r ≢ 1 modulo 7. For r ≡ 1 modulo 7 the new modulus 127 works whenever r ≢ 1 modulo 127. In the delicate class a = 3 one has 127 dividing k−3 exactly once, by expanding 128^((r−1)/7) modulo 127². The quotient stack would require 3 to be a square modulo 127. The contradiction includes r = 43. [OddLarge.lean](OddLarge.lean) certifies the final two examples.

## Reproduce the checks

From this directory with Python 3.10+ and assertions enabled, `python3 -B verify.py` checks the manifest, the recorded axiom reports and the independent coordinate construction at degree 30. For a full rebuild install elan and Git, then run the following in this directory. Use the supplied toolchain and Lake manifest.

```sh
lake exe cache get
python3 -B verify.py --rebuild
python3 -B recheck_kernel.py
```

The first download needs network access. Local checks used the pinned dependency cache, Lean 4.36.0 and Lean Pool revision fe4ae180880786344abaeff253be34ce33a7915b. The Lake build treats warnings as errors. The last command imports the external Mathlib dependencies alone, reads the full private payload of each local module in dependency order and invokes `Lean.Kernel.Environment.replay`. Compare with [Replay.txt](Replay.txt). This is a second pass through Lean's kernel, sharing the same implementation. [Audit.lean](Audit.lean) and [Axioms.txt](Axioms.txt) cover 429 declarations, allowing only propositional extensionality, classical choice and quotient soundness. No numerical script is trusted by Lean. To reproduce the case files and small witness table in an expendable copy run `python3 -B generate.py`.

## Provenance and limits

The 24 base proof modules are unchanged from [Fierthraix/spectral-moore-bounds at cf3f5db](https://github.com/Fierthraix/spectral-moore-bounds/tree/cf3f5db39145890852909660bc97b8d6c8bc08eb). The [earlier written note](https://github.com/Fierthraix/spectral-moore-bounds/blob/cf3f5db39145890852909660bc97b8d6c8bc08eb/SquareRootIntervals.md) stated 30 of the endpoint examples and the two even criteria. The original Lean theorem covered the interval strictly below √k. This extension supplies endpoint proofs and additional cases. No attempt is made to classify all projective planes. The separate arithmetic survey and the binary matrix characterization in DegreeScan.md have a different verification status. Only degrees and symbolic criteria proved in the Lean files are counted here.

