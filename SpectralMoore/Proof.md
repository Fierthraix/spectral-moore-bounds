# From possible graph orders to arithmetic certificates

Write \(K=k(k-1)\) and \(P(k)=2(K+1)\). The matrices below have integral entries until reduced modulo a prime. The notation \(\square_p\) includes zero.

## Graph statement and equality

In `StructuralMoore/Maxima.lean`, the set `SharpMoore.General.sortedOrders k b` consists of the orders of finite, simple, connected, \(k\)-regular graphs with at least two vertices and the entry at index one of the descending adjacency eigenvalue list at most \(b\). Multiplicity counts. The bound is one-sided. The proof transfers to the corresponding orthogonal-complement formulation and back. A projective plane of order \(k-1\) gives a bipartite incidence graph on \(P(k)\) vertices with second eigenvalue \(\sqrt{k-1}\). For attainment the proofs construct this witness under the prime-power hypothesis. They assume no plane at arbitrary order.

The inherited rigidity proof gives a partition into equal halves at equality. Each edge crosses the partition, each pair on either side has exactly one common neighbor and every vertex has the required degree. This is `ProjectiveDesign` in `GeneralRigidity.lean`. Our final statements use optimality over the whole set of feasible orders. They assert no uniqueness up to isomorphism of planes of a given order.

## Why the checks are sufficient

For \(k\ge17\), the graph reduction at \(\sqrt{k}\) forces any order strictly above \(P(k)\) to equal \(2(K+a)\), where \(1<a\le k\) and \(a\mid K\). Write \(b=1+K/a\), so the part size is \(ab\). Here \(b\) is an integer class count, distinct from the real spectral threshold. The graph supplies incidence and quotient matrices with class size \(a\). The old determinant and modular conditions are retained as a subset of the new necessary conditions. Failure of even one test excludes that order. Passing every test would only leave a possibility.

**Integral lifting.** In `BlockScale.lean`, given the compatibility identities there, the block matrix
\[
X=\begin{pmatrix}N&T^{\mathsf T} C\\ S&Q^{\mathsf T}\end{pmatrix},\qquad
U=\operatorname{diag}(I,-C)
\]
satisfies \(X^{\mathsf T} U X=dU\). In even dimension \(2h\), if \(d=p^{2v+1}u\) with \(p\nmid u\), then \((-1)^h\det U\in\square_p\). The singular reduction gives the zero square. In the nonsingular case absorb the square power into a second matrix, obtaining an equation of the form \(X^{\mathsf T}UX=pY^{\mathsf T}VY\) with \(V=uU\). Choose a solution minimizing the nonzero absolute determinant of \(X\). A shared modular kernel vector would allow division of a common transformed column by \(p\), contradicting minimality. The image under \(Y\) of the modular kernel of \(X\) is totally isotropic for \(V\), and the image of \(X\) is totally isotropic for \(U\). Nondegeneracy and the trivial common kernel force half rank. This gives the signed square assertion. See `Saturate.lean`, `HalfRank.lean`, `OddMultiplier.lean`.

**Unit parts.** The projected and augmented forms produce further restrictions even when the multiplier and class size share primes. For either \(z=k\) or \(z=k-a>0\), take \(z=p^{2i+1}x,\ a=p^t y\) with both unit parts prime to \(p\). Put
\[
 c=\begin{cases}-y&t\ \mathrm{even},\\xy&t\ \mathrm{odd}.\end{cases}
\]
When \(2h=K+a+b\), the incidence test for \(z=k\) requires \((-1)^h c^b\in\square_p\). When \(2h=b+1\), the quotient test for \(z=k-a\) requires \((-1)^h c\in\square_p\). A test is used only for integral \(h\). For \(k=16890,\ a=15\), the quotient multiplier is \(3^3\cdot625\), the class size is \(3\cdot5\), and \(h=9508508\). The required unit \(625\cdot5\) is 2 modulo 3. The older unstripped residues both vanish there. See `SingularI.lean`, `SingularQ.lean`, `UnitTests.lean`.

## Symbolic consequences

* `ThirtyTimes.plateau` proves the whole interval at \(k=30r\) whenever \(r\) and \(30r-1\) are prime and \(r\equiv131\pmod{432}\). The case \(r=563\) gives the maximum 570,510,422 at degree 16,890.
* `CubeFamily.plateau` applies at \(k=54r\) when \(r>13\) and \(54r-1\) are prime, \(r\equiv13\pmod{24}\), and some prime \(p\equiv3\pmod4\) occurs to odd multiplicity in \(6r-1\). The example \(r=3373\) uses \(6r-1=7^3\cdot59\).
* For \(k=2^r+1\) and odd \(r\ge5\), `proper_classes` forces \(3<a<k\), \(a\mid k\), \(a\) odd, and \(b\equiv1\pmod4\). The proof eliminates the even divisors, uses an odd-multiplicity prime witnessing that \(-1\) is nonsquare in a factor of \(2^r+1\), and uses a prime where 3 is nonsquare in \(2^r-2\) for \(a=3\). Then `odd_order_bound` gives \(n\le2(K+\lfloor k/3\rfloor)\).
* Define a directed graph on the distinct primes of an odd squarefree integer, with an edge \(p\to q\) when \(q\) is a quadratic nonresidue modulo \(p\). Write \(L\) for its row-sum Laplacian over \(\mathbb F_2\). For the preceding odd exponents, if \(k=3M\), \(M\) is squarefree, all its primes are 1 modulo 3 and every nonconstant two-coloring has a vertex with an odd number of outgoing edges across the cut, `cut_plateau` proves exact equality \(v=P(k)\). Equivalently, \(\ker L\) for \(M\) consists only of constants. There is no prescribed number of primes. The one-prime case uses \(r\equiv1\pmod6\) with no additional condition modulo 889. The exponents 49, 67 and 73 have two-prime \(M\).
* On the full prime set of squarefree \(k=2^r+1\) for odd \(r\ge5\), put \(A=L+\operatorname{diag}([{-1}/p])\), using 1 for a nonresidue and 0 otherwise. Write \(d=\dim\ker A\). Orient a candidate by \(y=a\) for \(a\equiv1\pmod4\) and \(y=k/a\) otherwise. At \(p\mid y\) the opposite product with a minus sign must be square. At other primes \(y\) must be square. Thus the indicator of \(y\) is a nonzero kernel vector. The product \(y\) determines \(a\) by its residue modulo 4. `exceptional_orders` bounds the number of distinct possible orders above the plane by \(2^d-1\), uniformly for thresholds up to \(\sqrt k\). A certificate \(BA=I-UV\) with \(d\) columns in \(U\) suffices, and one at the true nullity always exists. At \(r=35\), the only possible class size is 843 and the quotient obstruction at 6,793,147 eliminates it.
* For \(k=2m,\ m\ge9\) odd and squarefree, with \(k-1\) prime and a prime divisor of \(m\) equal to 3 modulo 4, `even_certificate_plateau` gives a second sufficient criterion. The diagonal correction on the primes of \(m\) uses \(-2\) in place of \(-1\). A rank-one remainder \(BA=I-vw^{\mathsf T}\) reduces the remaining requirements to a homogeneous candidate and at most two inhomogeneous candidates. The exact conditions on the support products appear in `EvenCertificate.lean`.

## An unbounded sequence, without primality assumptions on the degree

For \(r\ge5,\ r\equiv1\pmod6,\ k=2^r+1\), the complementary divisor \(z=k/a\) cannot equal 3. Indeed \(k\equiv3\pmod9\) and the projected test at 3 would require \(-1\) to be square. Every divisor greater than 1 other than 3 has a prime divisor \(p\ne3\). The order of 4 modulo this prime divides \(r\), is greater than 1 and is odd, so twice that order divides \(p-1\). Thus any exceptional \(a,z\) are both at least \(2\ell+1\) for the least prime divisor \(\ell\) of \(r\). This gives the bound in `scaled_upper`.

Fix \(B\ge1\). Choose an arbitrarily large prime \(r\equiv1\pmod{(B+6)!}\) by Mathlib's prime-in-progression theorem for residue one. The preceding order must equal \(r\), hence \(p=rt+1\). If \(1\le t\le B\), then \(r\equiv1\pmod{t+1}\), making \(t+1\) a proper nontrivial divisor of \(p\). Thus
\[
  P(k)\le v(k,\theta)\le 2\bigl(K+\lfloor k/(Br+1)\rfloor\bigr)
\]
throughout the interval. In `ExcessLimit.lean`, choose \(B=i+1\) and strictly increasing exponents. For any thresholds in their intervals, the normalized excess \((v_i-P(k_i))\log(k_i)/k_i\) lies between zero and \(4/(i+1)\). The Lean theorem `uniform_excess` includes the existence of the actual maxima and convergence to zero. It leaves the possibility of a positive sublinear excess.

