# The projective-plane bound at almost every prime predecessor in one progression

**Research manuscript, 31 December 2026.** The full statement below is formalized in Lean, from the graph reduction through the asymptotic count. `Endpoint.lean` gives the conclusions, and the verification record explains how to inspect and replay them. No historical priority is claimed.

## Statement

For connected simple \(k\)-regular graphs let \(v(k,\theta)\) be the largest order subject to the **second largest** adjacency eigenvalue being at most \(\theta\), with multiplicity. In [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14) the threshold is \(\sqrt{k}\). See also [Problem 2.1](https://arxiv.org/pdf/2512.09680#page=3) and [Gupta's closing discussion](https://arxiv.org/pdf/2611.00591#page=15). Our starting graph lemmas are those in the accompanying Lean sources, extending the [earlier square-root interval work](https://github.com/Fierthraix/spectral-moore-bounds/tree/98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd/ClosedMoore).

**Theorem.** Except for \(o(X/\log X)\) primes \(q\le X\) with \(q\equiv1\bmod4\), the following holds simultaneously for every \(\sqrt q\le\theta\le\sqrt{q+1}\).
\[
 v(q+1,\theta)=2(q^2+q+1).
\]
In this interval the maximizers are precisely incidence graphs of projective planes of order \(q\). In particular this gives infinitely many exact upper-endpoint equalities, with lower relative density at least \(1/2\) among prime predecessors. There is no claim that all the other primes fail or that a plane of given order is unique.

We use the [prime number theorem for fixed arithmetic progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf), quadratic reciprocity and [Mertens' estimates](https://math.mit.edu/classes/18.785/2017fa/LectureNotes18.pdf). We give the upper sieve argument, including uniformity in unbalanced rectangles. No theorem on prime pairs is needed.

## 1. What an improvement would force

Put \(q=2m-1\), \(m\) odd, \(k=2m\), \(K=k(k-1)\). Ignore \(m<9\). A projective plane over the field of \(q\) elements supplies the order in the theorem at the lower endpoint. The existing graph reduction at the upper endpoint forces any larger graph to have order \(2(K+a)\), with \(1<a\le k\), \(a\mid K\). Write \(b=K/a+1\). The following necessary conditions are part of the graph proof. Here square modulo a prime includes zero.

* When \(b\) is even, \(k-a\) is an integer square.
* For \(p\parallel k\) odd and \(2h=K+a+b\), \((-1)^h(1-b)\) is square modulo \(p\), and so is \((-1)^h(-a)^b\) when \(p\nmid a\).
* For odd \(p\parallel k-a\) and \(2h'=b+1\), \((-1)^{h'}(-a)\) is square modulo \(p\).

Only integral exponents \(h,h'\) are used. The notation \(p\parallel n\) means exact multiplicity one. The prime \(q=k-1\) divides \(a\) only when \(a=q\). Otherwise \(a\mid k\).

**Edge cases.** For \(a=k\) or \(k-1\) we have \(2h=k^2+k\), hence \(h\) odd. At any odd \(p\parallel m\), the first residue for \(a=k\) or the second for \(a=k-1\) forces \(-1\) square. Thus no \(p\equiv3\bmod4\) divides \(m\) exactly once. For a finite set of such primes the fraction of primes \(q\equiv1\bmod4\) meeting those avoidance conditions tends to \(\prod_p(1-1/p)\). Indeed \(p-1\) out of \(p(p-1)\) unit classes modulo \(p^2\) have \(p\parallel q+1\). Apply the fixed-modulus prime number theorem and the Chinese remainder theorem, then increase the finite set. The reciprocal sum in that progression diverges. Equivalently, for a finite set of these primes let \(Z\) count exact divisibilities. Pairwise independence in the limiting distribution gives \(\operatorname{Var}Z\le\mathbb E Z=\sum 1/p\), so the limiting upper probability of \(Z=0\) is at most \(1/\sum 1/p\). This variance proof is the route used in Lean. These edge cases therefore cost \(o(X/\log X)\).

**Even proper divisor.** Write \(a=2x<k\) and \(m=xz\). Then \(b=zq+1\) is even, so \(2x(z-1)\) is a square. Write \(x=dr^2\) with \(d\) odd and squarefree. Comparing prime valuations gives \(z=1+2dt^2\), \(t\ge1\), hence
\[
 m=dr^2(1+2dt^2),\qquad drt\le\sqrt{m/2}.
\]
There are \(O(\sqrt X\log^2 X)\) such triples, by summing \(\sqrt X/(dr)\) over \(d,r\le\sqrt X\).

**Odd divisor.** Write \(a=x>1\), \(m=xz\), \(x,z\) odd. Then \(b=2zq+1\equiv3\bmod4\), \(h=b(x+1)/2\) and \(h'=(b+1)/2\) is even. Put \(s=1\) if \(x\equiv3\bmod4\) and \(s=-1\) otherwise. Since \(q\equiv-1\) at primes dividing \(m\), the following are necessary at every odd prime \(p\).
\[
\begin{array}{rl}
p\parallel x,\ p\nmid z &\Longrightarrow 2sz\text{ square modulo }p,\\
p\parallel z,\ p\nmid x &\Longrightarrow -sx\text{ square modulo }p,\\
p\parallel 2z-1,\ p\nmid x &\Longrightarrow -x\text{ square modulo }p.
\end{array}
\tag{1}
\]
The third line uses \(k-a=x(2z-1)\). It supplies the extra half-dimension that makes the summation below converge.

## 2. A finite upper weight

For a finite collection of primes \(5\le p\le D^{1/20}\), let \(B_p\) be zero-one indicators of forbidden cells. Write \(g_p\) for their densities in the uniform residue spaces. Suppose \(0<g_p\le1/2\) and \(g_p\le3/p\). The model expectation makes the indicators independent with means \(g_p\). Use squarefree products \(d\) of these primes, including 1. Define
\[
 F_d=\prod_{p\mid d}\frac{g_p-B_p}{1-g_p},\qquad
 h_d=\prod_{p\mid d}\frac{g_p}{1-g_p},\qquad
 H=\sum_{d\le D}h_d,\qquad
 W=H^{-2}\left(\sum_{d\le D} F_d\right)^2 .
\]
This is nonnegative and equals 1 when no condition fails. Distinct \(F_d\) are orthogonal in the model, with second moments \(h_d\). Thus the model mean is \(1/H\).

For the full product distribution giving an integer \(d\) probability \(h_d/\prod_p(1+h_p)\), each prime is selected with probability \(g_p\). The expected value of \(\log d\) is at most \(3\sum_{p\le D^{1/20}}(\log p)/p\le(3/20)\log D+O(1)\). For sufficiently large \(D\), Markov's inequality leaves at least half the total mass below or at \(D\). Hence
\[
 H^{-1}\le 2\prod_p(1-g_p).
\]
Uniform constants cover bounded \(D\ge1\).

For summation keep \(W\) as a sum of products \(F_dF_e/H^2\). At most \(D^2\) terms occur, each bounded by 1 in absolute value. For conditions modulo \(p^2\) their periods divide \(\operatorname{lcm}(d,e)^2\le D^4\) in each coordinate. For conditions modulo \(p\) the corresponding bound is \(D^2\).

## 3. The rectangle estimate

Fix either sign \(s\). Use a dyadic rectangle with shorter coordinate \(u\in[U,2U)\), longer coordinate \(v\in[V,2V)\), with \(U=2^i\), \(V=2^j\), \(40000\le i\le j\). This fixed cutoff is harmless because the final limiting argument treats every bounded coordinate separately. Either coordinate may be \(x\). We show that the number of pairs satisfying (1) with \(2xz-1\) prime is
\[
 \ll \frac{UV}{(\log U)^{3/2}\log V}.
 \tag{2}
\]
Put \(D=2^{\lfloor i/100\rfloor}, E=2^{\lfloor j/100\rfloor}, w=2^{\lfloor i/2000\rfloor}, y=2^{\lfloor j/2000\rfloor}\), so \(w^{20}\le D\), \(y^{20}\le E\). The primality condition forbids divisibility by primes through \(y\), since \(2xz-1>y\).

**Small primes.** For \(5\le p\le w\) use the following disjoint forbidden pairs modulo \(p^2\).

1. \(p\parallel x\) and \(2sz\) nonsquare modulo \(p\).
2. \(p\parallel z\) and \(-sx\) nonsquare modulo \(p\).
3. \(2xz\equiv1\bmod p\).
4. \(p\parallel 2z-1\), \(x\not\equiv1\bmod p\) and \(-x\) nonsquare modulo \(p\).

In the last line \(x\ne0\bmod p\) is automatic and \(x\ne1\bmod p\) removes overlap with case 3. The counts in order are \(p(p-1)^2/2\), \(p(p-1)^2/2\), \(p^2(p-1)\), and \(p(p-1)((p-1)/2-\mathbf1_{p\equiv3\bmod4})\). Divide their sum by \(p^4\). The density \(g_p=5/(2p)+O(p^{-2})\) satisfies the bounds of Section 2. Form the weight \(W_S\) at level \(D\). Its model mean \(M_S\ll(\log U)^{-5/2}\) by Mertens' estimates.

**Large primes.** For \(\max(3,w)<p\le y\) and fixed \(u\), forbid the one class \(v\equiv(2u)^{-1}\bmod p\) when \(p\nmid u\). When \(p\mid u\), instead forbid \(v\equiv t\bmod p\), where the same integer \(0\le t\le4000\) is used for every such prime. For any fixed \(u<2U\) there are fewer than 4000 of these primes dividing \(u>0\), since \(p^{4000}\ge2U\) for each. Each such \(p\) exceeds 4001, and so excludes at most one candidate \(t\) for any given valid pair. Hence some shift works. Summing over shifts and signs costs at most a factor of 8002.

Use the second weight \(W_L\) at level \(E\) with \(g_p=1/p\). For each fixed \(u\) its mean \(M_L\ll\log U/\log V\) follows from the product estimate in Section 2 and the ratio of the two Mertens products. This also covers an empty large-prime range.

**Uniform summation.** Both weights are nonnegative. Enlarge the domain to \(0\le u<2U,\ 0\le v<2V\). For each fixed \(u\), the mean over \(v\) of a product of one small and one large summand factors by coprimality. For each of at most \(D^2E^2\) products the discrepancy from the exact mean times \(2V\) is at most twice its period, hence at most \(2D^4 E^2\). Crucially the large-prime mean, after summing its terms, is exactly \(M_L\) independently of \(u\). The remaining small-prime mean is then summed in \(u\), with discrepancy at most \(2 D^4\) per term and at most \(D^2\) terms. Thus
\[
 \sum W_S W_L
 \le 4UV M_S M_L + 4V M_L D^6+4U D^6 E^4.
 \tag{3}
\]
The first error fits (2) because \(D^6\le U^{0.06}\), and the second because \(D^6E^4\le V^{0.10}\). Keeping \(M_L\) in the first error is what allows arbitrarily unequal side lengths.

## 4. The small-divisor boundary and completion

For each fixed odd \(z\ge1\), the integer \(2sz\) is nonsquare since \(z\) is odd. By quadratic reciprocity, the primes where it is a nonsquare have divergent reciprocal sum. Exclude the finitely many primes dividing \(2z\). At each such remaining prime \(p\), the condition \(p\parallel x\) is forbidden, or equivalently \(p\parallel q+1\). The fixed-progression argument of Section 1 gives a zero-density exceptional set. Both possible signs may be considered separately.

For each fixed \(x>1\), use the third line of (1). The negative integer \(-x\) is nonsquare. Take primes \(p\) where it is nonsquare, omitting those dividing \(2x(x-1)\). Now \(p\parallel 2z-1\) is forbidden, equivalently \(p\parallel q-(x-1)\). Since \(x-1\) is a unit at these primes, again the forbidden proportion is \(1/p\). This explains why the exclusion \(x>1\) matters. The divergence assertion used twice here is the elementary consequence of the nonprincipal quadratic character of a nonsquare integer and the prime number theorem in its finitely many reduced residue classes.

Consider \(T\le m<2T\) with \(T\) large. For \(U=2^i\) the dyadic parameter \(V\) has only a bounded number of choices, because \(T/4<UV<2T\). Also \(V>\sqrt{T}/2\). Thus (2) summed over both signs, both coordinate orders, and \(i\ge I\ge1\) contributes at most
\[
 C\frac{T}{\log T}\sum_{i\ge I} i^{-3/2}
 \ll \frac{T}{\sqrt I\log T}.
\]
For fixed \(I\) the remaining smaller coordinates have only finitely many possible values, including 1, and the preceding boundary argument gives \(o_I(T/\log T)\). First let \(T\) tend to infinity and then \(I\) tend to infinity. Summing the resulting dyadic little-oh estimate (or bounding the range below \(\sqrt X\) trivially) proves that the odd case contributes \(o(X/\log X)\).

Together with the edge and even cases this proves the order assertion at the upper endpoint. Monotonicity and the plane witness give the full closed interval. The equality theorem of the graph reduction identifies the maximizers at order \(2(K+1)\). Finally, the fixed-modulus prime number theorem gives \(\sim X/(2\log X)\) primes \(q\equiv1\bmod4\), so the exceptional fraction tends to zero. \(\square\)

