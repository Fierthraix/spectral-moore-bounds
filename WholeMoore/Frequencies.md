# From square divisors to possible maximum orders

For background and notation see [Density.md](Density.md) and [Beyond.md](Beyond.md). Every result stated here is in the accompanying Lean sources. The probability space is the set of primes \(q\le X\), counted uniformly.

## Exact arithmetic distribution

For \(q\equiv3\bmod4\), let \(D\) be the largest odd integer with \(D^2\mid q+1\). For each positive odd \(d\) the relative density **among all primes** of \(q\equiv3\bmod4,\ D=d\) is
\[
 \rho_d=\frac{A}{d^2}
 \prod_{p\mid d}\frac{p^2-1}{p^2-p-1},
 \qquad A=\prod_p\left(1-\frac1{p(p-1)}\right).
\]
Indeed, require \(4d^2\mid q+1\), then exclude \((dp)^2\mid q+1\) for every odd prime \(p\). For a finite set of excluded primes containing all prime factors of \(d\), the prime number theorem in progressions gives initial mass \(1/\varphi(4d^2)\). The remaining multiplier for \(p\mid d\) is \(1-1/p^2\), and for \(p\nmid d\) it is \(1-1/(p(p-1))\). The square-divisor tail justifies removing the finite cutoff. This proves the formula in SquareFinite.lean and SquareDensity.lean.

The masses sum to \(1/2\). SquareVariation.lean proves convergence of the sum of absolute errors to zero, even controlling subsets that depend on X. The arithmetic has precedents. See [Broughan and Zhou, Theorem 3.1](https://kevinbroughan.nz/papers/flatandthin4.pdf#page=6) on the density of squarefree odd parts and [Clary and Fabrykowski](https://dml.cz/handle/10338.dmlcz/127940) on linear polynomials at primes in progressions. No priority is claimed for these formulas.

## Spectral implications

Set \(k=q+1,\ K=k(k-1),\ P=2(K+1),\ U=2k^2\). Except on a zero-density set, any maximum strictly between P and U has the form \(2(K+r^2)\) with odd \(r>1\) dividing D. Thus for any finite set S of positive odd integers, the lower density with candidates P, U and the values corresponding to nontrivial divisors of members of S is at least \(1/2+\sum_{d\in S}\rho_d\). See candidate_density in ListDensity.lean. The first half is the exact family \(q\equiv1\bmod4\).

For \(S=\{1,3\}\), the only additional value is \(P+16\). Here \(\rho_1=A,\ \rho_3=8A/45\). Artin509.lean checks a finite integer product directly in the kernel and ArtinStrict.lean bounds its remaining product by telescoping over odd integers. Together they give \(A>37368/100000\). Hence
\[
 \frac12 + A + \frac{8A}{45} > \frac{94}{100}.
\]
The formal conclusion is three_density. These are bounds on allowed lists, not estimates of the probability that a particular geometric construction exists.

For one prescribed nontrivial class size \(a\), its intermediate maximum occurs with density zero unless \(a\) is an odd square. For \(a=d^2\) with d odd the upper density is at most \(1/(2\varphi(d^2))\), since \(4d^2\mid q+1\) is necessary outside a zero-density set. This can exceed \(\rho_d\) because \(D\) may be a proper multiple of d. See FixedJump.lean and JumpBounds.lean. JumpLaw.lean gives a bound for arbitrary sets of class sizes by summing the arithmetic mass of the corresponding possible D.

For fixed \(Y\ge1\), the upper density of nontop maxima larger than \(2(K+Y^2)\) is at most \(4/(Y+1)\). SharpTail.lean uses finitely many prime progressions up to a second cutoff and the explicit uniform tail estimate above that cutoff. Reduction.lean proves an equivalence. The two-value dichotomy fails on a set of density zero exactly when every individual fixed odd square class size \(a>1\) gives an intermediate maximum on a set of density zero.

## A separate gap valid without any prime assumption

For degrees \(k\ge17\), if the maximum at \(\sqrt{k}\) is not the top value, no affine plane of order k exists. Consider a feasible order \(2(K+a)>2K\). Completing the two top cases as in Beyond.md excludes \(a=k,k-1\). Let \(h=k-a\). Since \(a\mid K\), also \(a\mid h(h-1)\). Write \(h(h-1)=ma\).

The case \(m=1\) gives \(k=h^2\). In that case the complementary quotient incidence structure completes the semiplane to a plane, a contradiction. This is the classical Baer subplane case of [Dembowski, §7.4](https://link.springer.com/book/10.1007/978-3-642-62012-6). The formal proof in BaerMatrix.lean, BaerBlocks.lean and BaerGraph.lean constructs the completion from the integer Gram identities and deletes one line to obtain affine blocks.

Consequently \(m\ge2\), giving \(h(h+1)\ge2k\), while the order is \(2k^2-2h\). For orders at most \(2K\) take \(h=k\). This yields upper_gap in JumpBounds.lean. No density argument enters this conclusion.

