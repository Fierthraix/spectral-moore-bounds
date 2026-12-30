# The spectral Moore maximum at degree 30

**The exact maximum is 1,742 throughout √29 ≤ θ ≤ √30.** The graphs are finite connected simple 30-regular graphs with second-largest adjacency eigenvalue at most θ. Every maximizer is the incidence graph of a projective plane of order 29 and has second eigenvalue exactly √29. No classification of projective planes up to isomorphism is assumed or claimed.

This establishes the degree-30 case of [Cioabă, Koolen, Nozaki and Vermette (2016), Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). See also [Cioabă, Gupta, Nozaki and Xiang, Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3). The [public draft](https://github.com/Fierthraix/spectral-moore-bounds/blob/cf3f5db39145890852909660bc97b8d6c8bc08eb/SquareRootIntervals.md) already asserted the endpoint. The 24 base Lean modules in this folder are unchanged from [commit cf3f5db](https://github.com/Fierthraix/spectral-moore-bounds/tree/cf3f5db39145890852909660bc97b8d6c8bc08eb). Their projective interval theorem stops strictly below √30. This local extension supplies the endpoint proof, checks the interpretation of λ₂ and proves the equality structure. The literature review in [LowerCheck.md](LowerCheck.md) cannot establish historical priority.

## Where to start

* [SecondOrdered.lean](SecondOrdered.lean) defines `orderedOrders` with entry 1 of Mathlib's descending, zero-indexed list `eigenvalues₀`, counting multiplicities. `SharpMoore.thirty_ordered` states that 1,742 belongs to this set and bounds every member. The bound is one-sided, allowing the eigenvalue −30. The file proves the equivalence with the orthogonal-to-constants predicate for regular graph adjacency matrices.
* [Thirty.lean](Thirty.lean) proves the endpoint and the closed interval via `thirty_maximum` and `thirty_closed`. It constructs the lower example using the projective plane over the field of 29 elements via [SpectralInterval.lean](SpectralInterval.lean). The separate [integer check](lowercheck.py) compares two coordinate descriptions for all 758,641 incidences and checks both Gram products.
* For the upper bound, [SharpClasses.lean](SharpClasses.lean) gives n = 2(870 + a) with 1 ≤ a ≤ 30 and a dividing 870. [SplitThirty](SplitThirty.lean), [ClassMatrix](ClassMatrix.lean), [BlockIncidence](BlockIncidence.lean) and [Semiplane](Semiplane.lean) turn the two vertex classes into integer matrix data. This step proves the existence of all the matrices the obstruction uses.
* For a > 1 there are eight possibilities. The quotient determinant modulo 13 eliminates 2, 6 and 10. Lifting a kernel modulo 3 or 5 and applying a determinant condition on an isotropic subspace eliminates 3, 5, 15, 29 and 30. [ResidueNotes.md](ResidueNotes.md) gives the matrices, ranks, residues and links to the proofs. This leaves a = 1.
* [Rigidity30.lean](Rigidity30.lean) constructs `Configuration.ProjectivePlane` on the two actual parts of size 871 with incidence given by adjacency. `extremizer_plane_thirty` proves its order.
* [EigenJump.lean](EigenJump.lean) proves a general result. For k ≥ 17, n > 2k(k−1) and λ₂ ≤ √k, `eigen_jump` gives λ₂ = √(k−1) at n = 2k(k−1)+2 and λ₂ = √k otherwise. In the first case two distinct points i, j on one side yield the eigenvector (A + √(k−1) I)(eᵢ − eⱼ). The two-step equations rule out any larger second eigenvalue. In the other case a repeated class forces equality at √k. Thus `below_projective` bounds n by 2k(k−1) whenever λ₂ < √(k−1).

## Verification

Use Python 3.10+ with assertions enabled. From this directory, `python3 -B verify.py` checks the source manifest, recorded axiom reports and independent lower construction. To run Lean too, install elan and Git, use the pinned Lean 4.36.0 toolchain and run

```sh
lake exe cache get
python3 -B verify.py --rebuild
```

The initial dependency download needs network access. The library uses the included Lake manifest and Lean Pool revision fe4ae180880786344abaeff253be34ce33a7915b. The local verification used cached pinned dependencies, a fresh project build with warnings as errors, and `lake env lean Audit.lean`. The audit permits only `propext`, `Classical.choice` and `Quot.sound`. The Python computation is a separate check and supplies no Lean proof step. Build products are omitted.

