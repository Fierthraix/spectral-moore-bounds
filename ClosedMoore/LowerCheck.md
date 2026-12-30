# Independent check of the degree-30 lower bound and problem statement

**Outcome.** The projective-plane example is valid. Every real cutoff at least $\sqrt{29}$ admits a connected 30-regular simple graph on 1,742 vertices. The computation below checks the construction from scratch. The separate upper bound is now proved in [Thirty.lean](Thirty.lean).

## Does the formal predicate describe the source problem?

[Cioabă, Koolen, Nozaki and Vermette, introduction](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=1) define the objective over connected regular graphs using the second largest adjacency eigenvalue. Their [Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14) asks for the value at the square-root cutoff for all degrees at least three. Degree 30 is one case.

In the published Lean project, [ProjectiveMoore.attainable](https://github.com/Fierthraix/spectral-moore-bounds/blob/main/SpectralInterval.lean) requires a finite connected simple graph of the prescribed degree and order. Every finite graph can be labeled by a finite type and supplied with a decidable adjacency relation. [MooreGap.SecondAtMost](https://github.com/Fierthraix/spectral-moore-bounds/blob/main/MooreGap.lean) bounds the eigenvalues on nonzero real vectors whose coordinate sum is zero.

These conditions express the intended eigenvalue bound. In the degree-30 setting there are at least 31 vertices. The constant vector is a 30-eigenvector. For each real vector $x$ the quadratic form of $30I-A$ is $\sum_{\{i,j\}\in E}(x_i-x_j)^2$. It is nonnegative, with kernel precisely the constants by connectivity. By real symmetric diagonalization, the orthogonal complement of the constants therefore has all the remaining adjacency eigenvalues, with multiplicity. Its largest eigenvalue equals $\lambda_2$. In particular a negative eigenvalue of $-30$ is allowed. Bounding absolute values would change the problem.

## Independent construction

The [formal witness](https://github.com/Fierthraix/spectral-moore-bounds/blob/main/ProjectivePlane.lean) uses affine labels plus parallel labels and a pole on each side. The script `lowercheck.py` instead enumerates all rays of nonzero triples over $\mathbb F_{29}$ and tests incidence by a zero dot product. The identification with the Lean labels is as follows.

| Label | Point | Line normal |
|---|---|---|
| Finite | $(x,y,1)$ | $(a,-1,-b)$ |
| Parallel | $(1,a,0)$ | $(1,0,-x)$ |
| Pole | $(0,1,0)$ | $(0,0,1)$ |

Run `python -B lowercheck.py` with Python 3.10 or later and assertions enabled. Only the standard library is required. A local run passed all 758,641 comparisons of the homogeneous and affine predicates. The graph has 26,130 edges and breadth-first layers of sizes 1, 30, 870 and 841. Both sides have degree 30. All 1,517,282 entries of the two Gram matrices were checked exactly using integer bitsets.

For the $871\times871$ incidence matrix $N$, the two Gram matrices equal $29I+J$. Each has eigenvalue 900 once and 29 with multiplicity 870. The adjacency matrix squares to their block diagonal sum. Conjugation by $\operatorname{diag}(I,-I)$ negates adjacency, so the spectrum is $\pm30$ once each and $\pm\sqrt{29}$ with multiplicity 870 each. The witness works throughout $[\sqrt{29},\sqrt{30}]$, including both endpoints. No floating-point comparisons enter this argument.

## What could be new?

The construction and optimality at $\sqrt{29}$ already follow from [Table 2 in the 2016 paper](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=4). The [published Lean interval theorem](https://github.com/Fierthraix/spectral-moore-bounds/blob/main/SpectralInterval.lean) also covers $[\sqrt{29},\sqrt{30})$. The additional target is the upper bound at $\sqrt{30}$, already claimed in the project's [public written draft](https://github.com/Fierthraix/spectral-moore-bounds/blob/main/SquareRootIntervals.md). The local project now formally verifies that endpoint and identifies all equality cases as incidence graphs of order-29 projective planes.

[Cioabă, Gupta, Nozaki and Xiang, Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3) revisit the square-root question. [Gupta, §8](https://arxiv.org/pdf/2611.00591#page=15) also identifies the need for further values. Searches combining spectral Moore bounds, the degree and order, square-root cutoffs, and elliptic semiplanes located no independent earlier determination of this endpoint. This search cannot establish novelty. The relevant design structures have a classical literature, including [Baker's elliptic semiplane construction](https://doi.org/10.1016/0097-3165(78)90082-1).
