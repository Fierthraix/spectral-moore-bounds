# Almost all degrees at the square-root cutoff

This note traces the local proof of [WholeClasses.lean](WholeClasses.lean), especially the weighted part of the argument. It is a source review. I found no mathematical gap in the steps below. I did not perform a second kernel replay for this review. The grid construction is named `wide_grid` in [WideSplit.lean](WideSplit.lean).

## Statement and scope

The source question is [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14), also stated in [Cioabă, Gupta, Nozaki and Xiang, Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3). Let \(K=k(k-1)\), and let \(v(k)\) be the largest order of a finite connected simple \(k\)-regular graph whose second adjacency eigenvalue in descending order, with multiplicity, is at most \(\sqrt k\). For all but \(o(X)\) integers \(17\le k\le X\), at least one of the following holds.

* \(v(k)=2k^2\), \(k\equiv0,3\bmod4\), and there is an affine plane of order \(k\).
* \(v(k)\le 2K\).
* \(v(k)=2(K+a)\), \(1\le a<k-1\), and either
  * \(k\equiv0,1\bmod4\), with \(a\) an odd square dividing \(K\), or
  * \(k\equiv3\bmod4\), with \(k=xn^2,\ a=xt^2,\ s^2x\equiv1\bmod t^2\). Here \(x\equiv3\bmod4\) is positive and \(s^2+t^2=n^2\) is primitive, \(s>0,\ 4\mid s,\ 1<t<n\), and \(t,n\) are odd.

These are necessary alternatives for a maximum. In particular, the arithmetic alternatives do not assert that corresponding graphs exist. Density here uses all integers as the denominator. No conclusion for an arbitrary sparse sequence follows by restriction.

## From the graph to a determinant

[Maxima](Maxima.lean) identifies the sorted model with the spectral test. [TypicalTop](TypicalTop.lean) gives existence using the clique and the upper bound \(2k^2\). By [GeneralObstruction](GeneralObstruction.lean) and [TestsOnly](TestsOnly.lean), any order above \(2K\) has form \(2(K+a)\), \(1\le a\le k\), \(a\mid K\), with both incidence and quotient tests for \(b=K/a+1\). [TopOrders](TopOrders.lean) shows that the top is attained exactly for an affine plane and that \(2(k^2-1)\) can never be the maximum. In the top case \(a=b=k\), if \(k\equiv1,2\bmod4\) the first residue forces \(-1\) square at every odd \(p\parallel k\). Avoiding exact divisors \(p\equiv3\bmod4\) costs density zero.

For \(a<k-1\), if \(a\) or \(b\) is even the rational square tests force \(k\) or \(h=k-a\) square. Indeed \(b\) even forces \(h\) square, and \(a\) even with \(b\) odd forces \(k\) square. When \(h\) is square \(a\mid h(h-1)\), \(h\ge2\). Summing the divisor bound \(\tau(j^2(j^2-1))\ll j^{1/2}\) for \(2\le j\le\sqrt X\) costs \(O(X^{3/4})\). See [WideEven](WideEven.lean) and [EvenSparse](EvenSparse.lean).

Assume \(a,b\) odd. Split \(a=xy\) with \(x\mid h,\ y\mid h-1\), possible since these factors are coprime. Put \(u=h/x,\ v=(h-1)/y\). Then
\[
 ux-vy=1,\quad k=x(u+y),\quad k-1=y(x+v),\quad
 a=xy,\qquad b=(x+v)(u+y)+1 .
\]
All four entries are positive. Write \(e=(-1)^{(K+a+b)/2}=(-1)^{(a+1)/2}\) and \(\eta=(-1)^{(b+1)/2}\). The tests in [Grid](Grid.lean) and [FixedLocal](FixedLocal.lean) require the following squares modulo \(p\), including zero.
\[
\begin{array}{c|c}
 p\parallel u &-\eta xy\\
 p\parallel x &\eta uy,\ e y(u+y)\\
 p\parallel u+y &-e xy
\end{array}\tag{1}
\]
Here \(p\parallel r\) means \(p\mid r\) but \(p^2\nmid r\). At \(p\mid x\) the determinant gives \(vy=-1\) modulo \(p\), so the second quotient residue and first incidence residue yield the two middle tests after multiplication by \(y^2\). When a relevant cofactor is zero modulo \(p\), the corresponding test in (1) is automatic.

For \(k\le2a\), [TypicalDensity](TypicalDensity.lean) at \(F=2\) already gives the primitive-triple alternative off density zero. It uses [TypicalCover](TypicalCover.lean), the \(O(X/(T+1))\) near-top tail in [LogFree](LogFree.lean), the transverse tails in [TailBoxes](TailBoxes.lean), and the bounded-pair and Euclidean estimates below. Equality \(k=2a\) is included. We concentrate on \(k>2a\), so \(y<u\).

## Charging divisors of the preceding integer

Set \(\gamma=37/50\). For any \(\epsilon>0\), [Normal](Normal.lean) chooses \(C>0\) so that at most \(\epsilon X\) degrees \(2\le k\le X\) fail
\[
 2^{\omega_r(k-1)}\le C(1+r)^\gamma\quad\text{for every integer }r\ge0,
 \qquad \omega_r(n)=\#\{p\le 2^r:p\mid n\}.
\]
Indeed put \(\delta=209/200\), so \(\delta^{16}\ge2\). Expanding over squarefree divisors and counting positive multiples gives
\[
 \sum_{2\le k\le X}\delta^{\omega_r(k-1)}
 \le X\prod_{p\le2^r}(1+9/(200p))\ll X(1+r)^{9/200}.
\]
The product bound uses \(1+c/p\le(1-1/p)^{-c}\) and [Mertens](Mertens.lean). On \(2^j\le1+r<2^{j+1}\) compare with cutoff \(2^{j+1}\) in the **index** \(r\). Markov's inequality costs \(O(XC^{-1/16}2^{-j/800})\) since \(\gamma/16-9/200=1/800\). The sum converges without a restriction on \(r\).

Call the remaining degrees ordinary. At primes \(p\ge11\) give weight \(B_p=1\) to any failure in (1), \(1/2\) to a remaining point with \(p\mid k-1\), and zero otherwise. A genuine ordinary record has \(\prod(1-B_p)\ge[C(1+r)^\gamma]^{-1}\) on **any** subset of primes up to \(2^r\), by [WidePass](WidePass.lean). One charge per prime suffices even where the two conditions intersect.

## Weighted upper sieve

For a rectangle of side lengths \(U,V,W\ge2^r\) take \(P=\{5\le p\le 2^{\lfloor r/2000\rfloor}\}\) over primes and \(D=2^{\lfloor r/100\rfloor}\), setting unused weights to zero. Suppose \(B_p\in[0,1]\) has complete mean \(g_p\le1/2\). The last variable has period \(p^2\), and its full-period sum depends only on the first two residues modulo \(p^2\). Write
\[
 H=\sum_{\substack{S\subseteq P\\\prod_{p\in S}p\le D}}\prod_{p\in S}\frac{g_p}{1-g_p}.
\]
For Boolean inputs \(b_p\), square the same truncated sum replacing \(g_p/(1-g_p)\) by \((g_p-b_p)/(1-g_p)\). This majorizes \(H^2\prod(1-b_p)\), by equality at the zero vertex and nonnegativity elsewhere. Interpolate **after squaring**, affinely in each coordinate, and substitute \(B_p\). Each pair term still has modulus at most one. Its full mean vanishes for distinct supports and is the corresponding summand of \(H\) for equal supports. Indeed CRT acts first on the last coordinate and then on the conditional means. Affine interpolation gives the Bernoulli second moment even at fractional inputs.

Each pair period divides \(\prod_{p\in S\cup T}p^2\le D^4\); there are at most \(D^2\) pairs, by unique factorization. Completing periods successively costs at most \(2D^4(UV+UW+VW)\) per pair. Thus
\[
 (UVW)^{-1}\sum\prod(1-B_p)\le H^{-1}+6D^6/2^r .
\]
See [SoftTerm](SoftTerm.lean), [SoftMass](SoftMass.lean), [SoftTriple](SoftTriple.lean) and [SoftCube](SoftCube.lean). For \(g_p\le3/p\), the full-product weighted mean of \(\log\prod_{p\in S}p\) is \(\sum g_p\log p\le6\log\max P\) when \(P\ne\varnothing\). Thus truncation retains at least half the mass. For \(g_p\ge\lambda/p-20/p^2\) except at primes dividing a fixed \(m\), the last display is
\[
 \ll (1+r)^{-\lambda}\prod_{p\mid m}(1+20/p).
\]
The finite Euler-product comparison and small \(r\) are handled in [SoftShape](SoftShape.lean), [SoftNumbers](SoftNumbers.lean) and [SliceNumerics](SliceNumerics.lean). The ordinary three-variable case uses \(m=1\). Two-variable boxes use a dummy coordinate of length \(2^r\).

## Local means and the main boxes

For \(\chi\) the Legendre symbol put \(c=\chi(e)(\chi(\eta)-1)\). For unit \(y\) the number of \(u\bmod p\) passing both middle tests is
\[
 P_0=(p+2-\chi(\eta)\chi(e)+\chi(e)+\chi(-\eta))/4.
\]
Scale \(u\) by \(y^{-1}\), expand each square indicator as \((1+\chi(t)+1_{t=0})/2\), and use \(\sum_t\chi(t(t+1))=-1\). See [WideCharacter](WideCharacter.lean) and [WidePrefilter](WidePrefilter.lean).

At fixed unit \(x\) or \(y\) modulo \(p^2\), solve the determinant for \(u\) or \(v\) respectively. The two means of \(B_p\) on the remaining free pair are
\[
 g_x=\frac{p(p-1)^2+p^3/2+p^2(p-1)/2-p(p-1)(1-\chi(-\eta))/4}{p^4},
 \qquad
 g_y=\frac{p(p-1)(9p-7+c)}{4p^4}.
\]
For \(x\) fixed the first and last failures contribute \(p(p-1)^2\) points in total. The half charge covers \(y=0\) or \(v=-x\bmod p\), correcting for its overlap with the first failure at \(xy=1\). For \(y\) fixed add \(p(p-1)(p-P_0)\) middle failures to the first and last failures. The half charge now has \(p^2(p-1)\) points before overlap, with the same correction. For \(p\mid y\), the determinant forces \(x,u\) units and the charge is always \(1/2\). Summing over \(y\) gives the three-variable mean
\[
 g=\frac{(p-1)((p-1)(9p-7+c)+2p^2)}{4p^4}.
\]
The normalization is by \(p^6\), including padded rows. The respective first-order coefficients are \(2,9/4,11/4\), with the stated inequalities at \(p\ge11\). See [WideWeight](WideWeight.lean), [WideCount](WideCount.lean), [WideSlices](WideSlices.lean) and [WideRate](WideRate.lean).

Set \(m=\min(x,y)\) and choose \(i,j,d\ge0\) by
\[
 2^i\le m<2^{i+1},\quad 2^{i+j}\le\max(x,y)<2^{i+j+1},\quad
 2^d\le u/y<2^{d+1}.
\]
Then \(v/x=u/y-1/(xy)\), and \(2^L\le k<2^{L+4}\) with \(L=2i+j+d\). The cover chooses \(m=y\) on equality. Individual [WideScale](WideScale.lean) boxes can overlap when \(j=0\); upper bounds only use inclusion. Put \(M=\min(j,d),\ R=\max(j,d)\).

When \(j\le d\), including equality, take base \((x,y)\) and other row \((v,u)\); the free parameter is \(\lfloor v/x\rfloor\). Otherwise take rows \((x,v),(y,u)\), with the row starting at \(m\) first, and parameter \(\lfloor\max(x,y)/m\rfloor\). For the second choice, equality \(x=y\) cannot occur since \(j>d\). Undo any row swap when evaluating the tests. For each primitive base the other row is a fixed integral completion plus a multiple of the base. Modulo \(p^2\) use the same completion if valid, otherwise any local completion, giving zero weight if none exists. Every completion appears once per parameter period when the base is primitive locally. Only the conditional sum must be periodic in the base. This proves the sieve hypotheses and recovers genuine records by [WideParam](WideParam.lean), [WideBox](WideBox.lean), [WideRecover](WideRecover.lean) and [WideOrient](WideOrient.lean).

The side lengths, up to swapping, are \(2^{i+1},2^{i+M+2},2^{R+1}\). Applying the sieve at \(r=\min(i,R)\) and the ordinary charge, then summing four sign choices, bounds the degrees per orientation by
\[
 \ll_C 2^L/(1+\min(i,R))^\alpha,\qquad
 \alpha=11/4-\gamma=201/100. \tag{2}
\]

## Thin boxes

Assume \(M\ge2i+2\). When \(m=x\), take the free pair \((r,s)=(v,y)\), with \(rs\equiv-1\bmod m\). When \(m=y\), take \((r,s)=(u,x)\), with \(rs\equiv1\bmod m\). Write
\[
 (r,s)=(r_0,s_0)+m(h_1,h_2)+m^2(q_1,q_2)
\]
with the first two pairs of digits in \([0,m)^2\). There are at most \(m\) initial pairs since \(s_0\) is a unit modulo \(m\). This remains true at \(m=1\). For \(p\parallel m=x\), the middle tests depend on
\[
 y\equiv s_0,\qquad u\equiv (r_0s_0+1)/m+h_1s_0+h_2r_0\pmod p.
\]
Thus \(u\) is uniform as \(h_1\) varies modulo \(p\). The pass proportion at odd \(p\) is \(P_0/p\le1/4+2/p\). At two this upper bound exceeds one, and prime powers of exponent at least two require no test. CRT over the distinct primes, then repetition to modulus \(m\), gives the product bound in [PreProduct](PreProduct.lean). For \(m=y\) all high digits are allowed but we include \(2^{-\omega(m)}\), since every prime of \(m\) divides \(k-1\). Here \(\omega(m)\) counts distinct primes.

Write \(z=1/4\) when fixing \(x\), \(z=1/2\) when fixing \(y\), and \(\lambda=7/4+z\). For the remaining pair \((q_1,q_2)\) the side lengths are \(U_t=\lfloor4\cdot2^t/m\rfloor+1\), \(t=d,j\). Both exceed or equal \(2^N\) with \(N=\lfloor M/2\rfloor\), and \(m^2U_dU_j\le25\cdot2^{j+d}\). For \(p\nmid m\) the step \(m^2\) is invertible modulo \(p^2\); hence the exact means above apply to every translate. For \(p\mid m\) set \(B_p=0\). Apply the sieve at \(N\), but use the ordinary bound at \(M\). Indeed \(m\le2^M\), and primes charged from \(m=y\) are disjoint from the active sieve primes. This is a **single** charge of \(C(1+M)^\gamma\). See [WideInitial](WideInitial.lean), [WideCode](WideCode.lean), [ShiftModel](ShiftModel.lean), [ShiftSieve](ShiftSieve.lean) and [ShiftCost](ShiftCost.lean).

Multiplying the prefilter cardinality by the extra charge when fixing \(y\) and by the omitted-prime correction costs at most \(m^2 f_z(m)\), where
\[
 f_z(m)=\prod_{p\mid m}(1+20/p)
 \begin{cases}1 & p^2\mid m,\\ z+20/p & p\parallel m.\end{cases}\right]
\]
This product uses one displayed case factor for each prime. Since \((1+M)^\lambda\le8(1+N)^\lambda\), the combined count over initial pairs and high digits at fixed \(m\) is
\[
 \ll_C m\,2^{j+d}f_z(m)/(1+M)^{\lambda-\gamma}.
\]
Counting decoded images only decreases cardinality. See [ShiftFactor](ShiftFactor.lean), [ShiftArithmetic](ShiftArithmetic.lean), [SliverBound](SliverBound.lean) and [WideFinal](WideFinal.lean).

[Average](Average.lean) proves \(\sum_{2^i\le m<2^{i+1}} f_z(m)\ll 2^i/(1+i)^{1-z}\). To see this, the harmonic sum to \(T\ge2\) is bounded by the product with local factors \(1+z/p+O(p^{-2})\), hence by \(O((\log T)^z)\). For every prime power \(q\), \(f_z(dq)\ll f_z(d)\) even when \(q\) and \(d\) share a prime. Sum \(\log m=\sum_{q\mid m}\Lambda(q)\), and use Chebyshev's \(\sum_{q\le T/d}\Lambda(q)\ll T/d\). This bounds \(\sum_{m\le T}f_z(m)\log m\) by \(O(T(\log T)^z)\). Divide on the dyadic interval, treating \(i=0\) directly.

Consequently, for \(i\le M\), the second bound is
\[
 \ll_C\frac{2^L}{(1+i)^{3/4}(1+M)^{63/50}}. \tag{3}
\]
Indeed \(\lambda-\gamma=63/50+(z-1/4)\), so the excess exponent can be transferred to \(1+i\). If \(i\le M<2i+2\), (2) implies (3) with loss at most four. This includes the short-range tie \(i=M\); the equality \(M=2i+2\) uses the thin calculation. See [AnisoAverage](AnisoAverage.lean).

## Summation and the residual cases

At fixed \(L\) set \(a_0=\min(i,R)\), \(b_0=M\), the two smallest indices in either order. If \(i\le M\) use (3); otherwise use (2). Both bounds divided by \(2^L\) are
\[
  \ll_C (1+a_0)^{-201/200}(1+b_0)^{-201/200}.
\]
Each projection to two named coordinates is injective on \(2i+j+d=L\). Sum over all three projections to allow ties. The product series is summable, so the tail with \(\max(a_0,b_0)>J\) tends to zero uniformly in \(L\). This condition is exactly the complement of
\[
       (i\le J\ \text{and}\ M\le J)\quad\text{or}\quad R\le J.
\]
The sum of \(2^L\) up to \(\lfloor\log_2 X\rfloor\) is at most \(2X\). Thus [AnisoSum](AnisoSum.lean) and [WideFinal](WideFinal.lean) give a uniformly small fraction of \(X\).

With \(J\) fixed, [WideResidual](WideResidual.lean) gives bounded \((x,y),(x,v)\) or \((y,u)\), or \(u+v\le B\lfloor\sqrt X\rfloor,\ y\le Bu,\ x\le Bv\) with \(B=2(2^{J+1})^2\). The last case has density zero by [EucBalance](EucBalance.lean), explained in [EuclidNote](Euclidean.md). For bounded pairs a fixed signed nonsquare cannot pass on all large exact prime divisors of a fixed nonconstant affine form in \(k\), except on density zero. A reduced progression of nonresidue primes has divergent reciprocal mass, and the events of exact divisibility have limiting probabilities \(1/p-1/p^2\) and are pairwise independent by CRT after ignoring primes of the leading coefficient. See [SignedAP](SignedAP.lean), [FixedVariance](FixedVariance.lean), [FixedDensity](FixedDensity.lean), [FixedXY](FixedXY.lean) and [FixedPairs](FixedPairs.lean).

* Fixing \(x,y\), test \(k-xy\) and \(k\). Both \(-\eta xy,-e xy\) must be integer squares. Thus \(a\) is square and \(a,b\equiv1\bmod4\), so \(4\mid K\).
* Fixing \(x,v\), test \(vk+x=x(x+v)u\) and \(k\). The squares \(\eta xv,e x(x+v)\) imply \(e=\eta=1\) and \(x,v,x+v\) squares. Since \(x\) is odd, \(4\mid v\), so \(ux\equiv1\bmod4\). Now \(b-a=2ux+uv\equiv2\bmod4\) contradicts \(a,b\equiv3\bmod4\).
* Fixing \(y,u\), test \(k\). The squares \(\eta uy,e y(u+y)\) give \(u=s^2,\ y=t^2,\ u+y=n^2\) by coprimality. Since \(t\) is odd, \(4\mid s\), and \(t>1\) by the gap between positive squares. Both signs are positive, so \(a\equiv3\bmod4\) and \(x,k\equiv3\bmod4\). The determinant gives the displayed congruence.

In [UniversalTail](UniversalTail.lean), first choose \(C\) for a prescribed error, then the two orientation cutoffs for this fixed \(C\), then let \(X\) grow with their maximum fixed. The finitely many remaining errors have density zero. This proves the stated alternatives in [WholeClasses](WholeClasses.lean). In residue two the upper bound \(2K\) applies to every admissible graph off density zero. In residues zero and one, excluding the top order, the excess above \(2K\) exceeds any given allowance tending to infinity only on density zero, by [ExcessTail](ExcessTail.lean) and the square-divisor tail of \(k(k-1)\). Neither deduction gives a universal constant bound.
