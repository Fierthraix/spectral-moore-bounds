# The other prime progression and the two largest orders

This note supplements [Density.md](Density.md). Put \(q=k-1\), \(K=k(k-1)\), \(P=2(K+1)\) and \(U=2k^2\). Throughout the spectral threshold is at most \(\sqrt k\). We may discard \(k<17\) in density statements.

## 1. A geometric alternative valid for every k ≥ 17

The graph reduction for any feasible order above \(2K\) gives two parts of size \(K+a\), partitioned into classes of size \(a\). Every point belongs to \(k\) lines of size \(k\). Two distinct points of one class have no common line. Points of different classes have exactly one. The dual statements hold too.

At \(a=k\) add the point classes as lines. At \(a=k-1\) add a new point and adjoin it to each class to form a new line. In both cases the result consists of \(k^2\) points with \(k\)-point lines and a unique line through each pair. This is an affine plane. For example, at a point outside a given line there are \(k+1\) lines, exactly \(k\) meeting the given line, hence one parallel. Conversely delete a whole parallel class in the first construction, or delete one point and its pencil of lines in the second. These are instances of classical semiplane geometry. See [Dembowski, Finite Geometries, §7.4](https://link.springer.com/book/10.1007/978-3-642-62012-6) and [Jungnickel, Divisible Semiplanes, Arcs, and Relative Difference Sets](https://doi.org/10.4153/CJM-1987-051-1).

For the spectral converse, let \(N\) be the resulting incidence matrix and \(B\) the matrix whose entries are 1 for same-class pairs, including the diagonal. Then
\[
 NN^{\mathsf T}=kI+J-B .
\]
The row and column sums are \(k\). For a positive eigenvalue \(t>\sqrt k\) of the bipartite adjacency matrix on the zero-sum subspace, the point coordinates sum to zero, by the two regularity equations. Its point part \(v\) satisfies \((t^2-k)v=-Bv\), impossible for nonzero \(v\) since \(B\) is positive semidefinite. The construction is connected. The formal proof in LiftSpectrum.lean uses the equations on each class directly.

Thus **either of the two orders U and U−2 is feasible at the endpoint exactly when an affine plane of order k exists**. The general upper bound is U. In particular U−2 is never the maximum. See PlaneEdges.lean through PlaneDeletion.lean. The extra Nonembedding.lean argument bounds \((k-a)^2\le k\) for induced point-line restrictions of a projective plane of order \(k\), leading to \(a=k,\ a=k-1\), or \(k=(k-a)^2\). It does not classify all abstract semiplanes.

## 2. Arithmetic when q ≡ 3 mod 4

Now assume q prime, \(4\mid k\), and \(1<a<k-1\). Since \(a\mid K\) and \(k-1\) is prime we have \(a\mid k\). Put \(b=K/a+1\).

**Even a.** The rational determinant tests require both \((k-a)^{b-1}k^2\) and its product with \(k^{K+a-b}\) to be squares. If \(b\) is odd this forces \(k\) square. Otherwise \(k-a\) is square. Write \(a=dr^2\) with \(d\) squarefree. Since \(a\mid k\), the second case gives \(k=dr^2(1+dt^2)\) for positive \(t\). Hence \(drt\le\sqrt k\). Counting these triples costs \(O(\sqrt X\log^2 X)\) up to \(X\), negligible compared with the number of primes.

**Odd a.** Set \(a=x\) and \(k=2xz\). Now \(z\) is positive and even. Write \(s=(-1)^{b(x+1)/2}\). The quotient and incidence tests imply the following square conditions for odd primes.
\[
\begin{array}{rl}
p\parallel x,\quad p\nmid 2z-1&\Longrightarrow 1-2z\text{ square modulo }p,\\
p\parallel z,\quad p\nmid x&\Longrightarrow -sx\text{ square modulo }p,\\
p\parallel 2z-1,\quad p\nmid x&\Longrightarrow x\text{ square modulo }p .
\end{array}
\]
In particular the first and last tests use different outputs of the stacked quotient test. Its exponent \((b+1)/2\) is now odd. At fixed \(z\), \(1-2z<0\) is nonsquare. At fixed nonsquare \(x\), the third line gives the necessary nontrivial character. These handle both small-coordinate boundaries exactly as before.

For the uniform sieve, the first cell can overlap the second when \(z=0\bmod p\) only if \(1\) is nonsquare, which is impossible. In the last cell omit \(x=1\) to avoid the primality hyperbola, and also omit \(x=-1\) to preserve the old density when \(-1\) is nonsquare. PlusCells.lean transports the original cells by an injection, proving exactly the same cardinality. The mean, rectangle estimate and convergence arguments now apply unchanged. An odd square \(x\) remains possible. Its occurrence is a necessary condition and no existence of a lift is inferred from it.

Combining both prime progressions proves the density-one restriction in PrimeShape.lean. At a nontop maximum the permitted square size \(a\) is 1 modulo 8, giving the residue modulo 16.

## 3. The square-divisor tail

For fixed \(Y\) exclude primes with some \(d>Y\) satisfying \(d^2\mid q+1\). For \(E=\lfloor X^{1/8}\rfloor\), handle \(d\le E^2\) by the one-row specialization of the sieve, with the residue \(d^2v\equiv1\bmod p\) forbidden at sieving primes not dividing d. Primes q smaller than the sieve threshold are counted separately. Writing integers as a square times a squarefree part gives
\[
 \log(E+1)\le 2\left(\sum_{a\mid d}1/a\right)J
\]
for the truncated sieve mass \(J\). Sum the main terms by interchanging the divisor sums and use the direct progression count for \(d>E^2\). TailLimit.lean proves the explicit bound, for \(X>1\),
\[
 \frac{\#\{q\le X:q\ {\rm prime},\ \exists d>Y,\ d^2\mid q+1\}\log X}{X}
 \le \frac{576}{Y+1}+\frac{56}{E}.
\]
This estimate is uniform in Y. For any growing H, take the largest \(d\le X\) with \(2d^2\le H(k)\) for all \(k\ge\lfloor\sqrt X\rfloor\). This cutoff tends to infinity. Smaller k are negligible and the displayed bound controls the rest. No monotonicity of H is necessary.

## 4. Why Artin's constant appears

Among all primes, the density of \(q\equiv3\bmod4\) with no odd prime square dividing \(q+1\) equals
\[
 A=\tfrac12\prod_{p>2}\left(1-\frac{1}{p(p-1)}\right).
\]
For finitely many exclusions the formula follows from the prime number theorem in fixed progressions. The previous tail bound justifies the infinite limit. ArtinProduct.lean identifies the unordered product and ArtinValue.lean proves \(A>37/100\) without numerical approximation. For those primes no odd square \(a>1\) can occur. Removing the zero-density exceptions and combining the disjoint \(1\bmod4\) family gives the lower relative density \(1/2+A\) for the two-value dichotomy.

