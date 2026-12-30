# A gap below Moore order at the diameter-two spectral threshold

For k≥2 set λ=(√(4k−3)−1)/2. The known bound v(k,λ)≤k²+1 becomes k² except at degrees 2,3,7 and possibly 57. [Cioabă, Koolen, Nozaki and Vermette, Problem 5.4](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=15) asks for the exact maximum. We give the following improvement, leaving the exact value open in general.

**Theorem.** A connected simple k-regular graph of order n and second adjacency eigenvalue at most λ is either a Moore graph of diameter two or satisfies
 n < (k+λ+1)(3k−λ+1)/4.
Thus, outside the Moore cases, n≤(3/4+o(1))k². At degree 57, for example, either n=3250 or n≤2680 by parity.

## Proof

Write A for the adjacency matrix and −t for its least eigenvalue. Define
 F=A²+A−(k−1)I−J,  r=k²+1−n,  d=k+λ+1,  ε=dr/n.
The integer matrix F has zero diagonal, constant row sum r and Fᵢⱼ≥0 on edges. Set
 D=εJ−(A+(λ+1)I)F.
On constants D vanishes. On a nonprincipal eigenvector of A with eigenvalue x, its eigenvalue is (λ−x)(x+λ+1)² since λ(λ+1)=k−1. Thus D and (A+tI)D are positive semidefinite.

The diagonal of D is ε−(AF)ᵢᵢ≤ε, so r≥0. Expanding (A+tI)D and substituting A²=F+J+(k−1)I−A on its diagonal gives, at every vertex i,
 (k+t)ε ≥ r+∑ⱼ Fᵢⱼ²+(λ+t)(AF)ᵢᵢ ≥ r+∑ⱼ |Fᵢⱼ|.       (1)
The second step uses integrality. For r=0 this implies F=0, meaning each pair of distinct vertices is joined by exactly one path of length one or two. This is the Moore case.

Assume r>0. The absolute row sums are at least r. Their maximum is also at least t²−t−k+1, the eigenvalue of F corresponding to −t. Hence
 t≥2n/d−k,      t²−t−k+1+r−(k+t)ε≤0.                 (2)

Put t₀=(k−λ+1)/2, n₀=d(k+t₀)/2 and r₀=k²+1−n₀=t₀²−t₀−k+1. Suppose n≥n₀. Then t≥t₀, and r₀≥r>0 implies t₀>1. Also
 ε≤ε₀=2r₀/(k+t₀)<2(t₀−1).
Consequently the quadratic expression in (2) increases strictly with t on [t₀,∞). At t=t₀ it equals
 r₀+r−2n₀r/n ≥ r₀−r ≥0.
Equality requires n=n₀ and t=t₀. In that case (k+t)ε=2r holds, hence (1) forces every diagonal entry of (A+tI)D to vanish. As this matrix is positive semidefinite it vanishes identically. All nonprincipal eigenvalues of A now belong to {−t,λ,−λ−1}, so F has spectrum contained in {r,0}, using t²−t−k+1=r. This contradicts its zero trace and its positive row sum. Thus n<n₀, as claimed.


## Formal proof

[MooreGap.lean](MooreGap.lean) proves `MooreGap.moore_gap` directly on a Mathlib finite simple graph. The hypothesis `SecondAtMost` bounds each real adjacency eigenvalue with a nonzero eigenvector orthogonal to constants. This is the usual second-eigenvalue condition for a regular graph, since a constant eigenvector can be the first member of an orthonormal eigenbasis. The Moore conclusion includes the order and the literal identity $(A^2+A)_{ij}=1$ for every distinct pair, over the natural numbers. The separate theorem `degree_57` includes the parity step via the handshaking lemma. The alternative of order 3250 is left open.

The formal proof obtains strictness directly in the local estimate. Replace the principal eigenvalue of A by λ, using $S=A-(k-λ)J/n$, and put $q(x)=x^2+x-k+1$. Let $x_j$ be the eigenvalues of S and $u_j$ a real orthonormal eigenbasis. Let $t=\max(0,-\min_j x_j)$. At each fixed vertex i, [MooreMoment.lean](MooreMoment.lean) and [MooreWeights.lean](MooreWeights.lean) give the weighted identities
$$
 \sum_j q(x_j)u_j(i)^2 = -r/n,
$$
$$
 \sum_j -(x_j+t)(x_j+λ+1)q(x_j)u_j(i)^2
 = (k+t)ε-r-(F^2)_{ii}-(λ+t)(AF)_{ii}.
$$
Every term on the second left side is nonnegative. If $r>0$ and $q(-t)\ge0$, some term of the first sum is strictly negative. Its eigenvalue is strictly above $-t$ and strictly between the two roots of $q$. Thus the second sum is strictly positive. This rules out equality directly at the last step of (2). The [integer estimates](MooreMatrix.lean) and [real inequalities](MooreScalar.lean) complete the argument. No graph enumeration enters this proof. Priority remains unverified.
