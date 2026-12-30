# The spectral Moore problem at the square-root threshold

[Problem 5.1 of Cioabă, Koolen, Nozaki and Vermette](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14) asks for the largest possible order of a connected $k$-regular graph with second eigenvalue at most $\sqrt k$. Their upper bound is $2k^2+k^{3/2}-k-\sqrt k+1$. See also [Gupta, §8](https://arxiv.org/pdf/2611.00591#page=15). We prove

$$
 v(k,\sqrt k)\le 2k^2\qquad(k\ge9).
$$

[SharpMoore.lean](SharpMoore.lean) proves this for every nonempty finite simple graph satisfying the degree and spectral hypotheses. The spectral bound uses adjacency eigenvectors orthogonal to constants, as in [MooreGap.lean](MooreGap.lean). No classification, graph search or conjectural input enters the proof. The [longer draft](SharpSmall.md) examines smaller degrees with additional arguments outside Lean. The affine completion for every degree at least nine is now formalized below. The question at all degrees is still open here, in particular when no affine plane exists. No priority claim is made.

## Formal argument

Suppose $n>2k^2$, put $s=\sqrt k$, let $A$ be adjacency, $J$ all ones, $R=A^2-kI$,
$$
 q=k(k-1)/n,\qquad r=(k-s)/n,\qquad E=q(k+s).
$$
The [spectral form](SharpForm.lean) $M=sI-A+rJ$ is positive semidefinite. For $u_i=(A+sI)e_i$, put $D_{ij}=u_i^TMu_j$. The [local identities](SharpLocal.lean) are
$$
 Mu_i=q\mathbf1-R e_i,\qquad
 D_{ij}=E-\sum_{a\sim i}R_{aj}-sR_{ij}.
$$
Here $R$ counts common neighbors off the diagonal and is zero on it. Thus $D_{ii}\le E$, so $D_{ij}\ge-E$. For an edge $ij$ the sum is at least $k-1$ from its other neighbors. Since $2E<k+s-1$ this gives $R_{ij}=0$. In a four-cycle the sum for each edge would be at least $k$ and opposite vertices have at least two common neighbors. The sum of the sixteen entries of $D$ on the cycle would be at most $16E-8k-8s<0$. Hence [triangles and squares are excluded](SharpGirth.lean).

The [second neighborhood](SharpShell.lean) $S_i$ is now the support of the zero-one row $R_i$, of size $k^2-k$. Put $B_i=S_i\cup\{i\}$. For any edge $ij$, let $o$ be the number of vertices outside $S_i\cup S_j$. It includes $i,j$. The indicator of this complement has squared $M$-length strictly less than $so+ro^2$, since it includes the edge $ij$, and its $M$-pairing with $u_i+u_j$ is $2qo$. Therefore [Cauchy–Schwarz](SharpOverlap.lean) gives
$$
 (2qo)^2< (so+ro^2)(4E-2(k-1)),\qquad
 (k-s)o < (2k(k+s)-n)s< 2k^2 .
$$
Since $k\ge 3s$, $o<3k$. Consequently each edge has
$$
 |B_i\cap B_j|+n < 2k^2+k .
$$

On a [five-step closed walk](SharpOdd.lean) any vertex lies in at most two more of the $B_i$ than of their consecutive intersections, counting with multiplicities. Thus
$$
 5(k^2-k+1)\le 2n+5(2k^2+k-1-n).
$$
This contradicts $n>2k^2$ and $10k\le k^2+9$. So consecutive $B_i$ are disjoint, since any intersection yields such a walk. A [seven-step closed walk](SharpSeven.lean) would give $7(k^2-k+1)\le 3n$ by the same counting, impossible since $n\le2k^2+k-1$.

## Finishing without a diameter or bipartiteness assumption

Fix $x$. Let $Q$ be the union of the neighborhoods of $S_x$. An edge within $Q$ would close a walk of length seven via $x$. Thus $Q$ is independent and $2|Q|\le n$ by regularity. Put $Z=V\setminus(S_x\cup Q)$. For $i\in Z$, $D_{ix}=D_{ii}=D_{xx}=E$. The form vanishes on $u_i-u_x$, giving $Mu_i=Mu_x$. Thus the [columns of R](SharpTwins.lean) at all vertices of $Z$ agree. Distinct such vertices have no common neighbor. They are also nonadjacent since their $D$ entry is $E$. They have no neighbors in $S_x$ by definition. Their disjoint neighborhoods therefore lie in $Q$, giving $k|Z|\le |Q|$.

Finally $n\le |Z|+k^2-k+|Q|$ implies $n\le 2k^2$, a contradiction.

## Exact extremum at prime powers

[SpectralMaximum.lean](SpectralMaximum.lean) proves that $2k^2$ is the **greatest attained order** for every prime power $k\ge9$. The classical example, also given in [Cioabă, Koolen and Nozaki](https://www.numdam.org/item/10.5802/alco.71.pdf#page=9), is an affine plane with one parallel class of lines deleted. The formalization [AffinePlaneBound.lean](AffinePlaneBound.lean) uses two copies of pairs over a field of size $k$. The incidence rule is $y+b=xa$ for a point $(x,y)$ and a line $(a,b)$. Each vertex sees one neighbor for each first coordinate on the other side. Points with different first coordinates share a line, which also gives connectivity.

For $Tf(x,y)=\sum_a f(a,xa-y)$, the adjacency operator acts by swapping the two sides and applying $T$. Reindexing the finite field gives
$$
 \sum_y Tf(x,y)=\sum_{a,b} f(a,b),\qquad
 T^2f(x,y)=k f(x,y)+\sum_{a,b}f(a,b)-\sum_b f(x,b).
$$
If an eigenvector sums to zero and has eigenvalue above $\sqrt k$, each side must sum to zero separately by the first identity. Then each fiber over a first coordinate sums to zero. By the second identity the eigenvalue squared must be $k$, a contradiction. The construction uses Mathlib's Galois fields.

## An exact interval immediately below the threshold

For $k\ge17$ and $\theta<\sqrt k$, [SharpBelow.lean](SharpBelow.lean) proves $v(k,\theta)\le 2(k^2-k+1)$. For a prime power $q=k-1$ the bound is attained throughout $\sqrt q\le\theta<\sqrt{q+1}$. In particular [SpectralInterval.lean](SpectralInterval.lean) gives
$$
 v(17,\theta)=546\quad(4\le\theta<\sqrt{17}),\qquad v(17,\sqrt{17})=578.
$$

Here is how the proof changes. Suppose $n>2k(k-1)$ so that $2E<k+s$. If an edge belongs to a triangle, each incident diagonal entry of $D$ is at most $E-1$, and the edge entry is at most $E-(k-1)-s$. The sum of the four entries is negative, a contradiction. The square exclusion works unchanged. The same Cauchy–Schwarz estimate gives
$$
 (s-1)(o-2k)\le 4k-1.
$$
Since $s\ge4.1$ and $k\ge17$, this forces $3o+4\le10k$ by integrality. Hence $3(|B_i\cap B_j|+n)+4\le 6k^2+4k$ for every edge. Inserting this into the five-step count and using $n\ge 2k(k-1)+1$ gives $3k^2-53k+34\le-1$, impossible. The seven-step count again contradicts the order bound from any edge.

Distinct vertices $i,j$ in $Z$ would now give a nonzero eigenvector $u_i-u_j$ of eigenvalue $s$, orthogonal to constants. The strict cutoff excludes this, so $|Z|\le1$ and $n\le1+k^2-k+n/2$.

For attainment, [ProjectivePlane.lean](ProjectivePlane.lean) adds one vertex for each first coordinate and a pole on each side of the field construction. Finite vertices meet the new index matching their first coordinate. Each pole meets all the opposite indices and the other pole. This is the classical projective plane incidence graph. The new incidence operator satisfies $T^2=qI+J$, giving the required cutoff. The Lean theorem quantifies over every real cutoff in the indicated interval.

## What attaining the bound forces

The strict estimate on the complement of two neighborhoods also works at $n=2k^2$, even in degree nine. To see this, use the weaker hypothesis $2E<k+s$ to exclude triangles as in the interval proof. For $k\ge17$ the entire argument works whenever $n>2k(k-1)$.

[SharpSides.lean](SharpSides.lean) proves that $Q$ and its complement $P$ are both independent. Indeed, all neighbors of $S_x$ lie in $Q$ by definition, and $Z$ is independent. Thus $|P|=|Q|=n/2$. The sets $S_x,Q,Z$ are disjoint since a vertex in both $S_x$ and $Q$ would give an odd closed walk of length five.

For $i\in P$, the corresponding set $Q_i$ is contained in $Q$ by parity, so must equal $Q$. Hence $Z_i=P\setminus S_i$. Recall that $R$ has identical columns at vertices of $Z_i$, and $i\in Z_i$. Thus $j\in Z_i$ implies $S_j=S_i$ and $Z_j=Z_i$. These sets partition each side into classes of size $z=n/2-k(k-1)$. Distinct points share exactly one neighbor across classes and none within a class. This implies the following [restriction on orders](SharpClasses.lean).
$$
 n=2\big(k(k-1)+z\big),\qquad 1\le z\le k,\qquad z\mid k(k-1).
$$

At $n=2k^2$, add the classes as new lines to the neighborhoods of vertices of $Q$. The theorem [affine_completion](SharpCompletion.lean) proves that $P$ has $k^2$ points, every line is a $k$-subset of $P$, and any two distinct points lie on exactly one line. These are the design parameters of an affine plane. In ordinary geometric language, the original graph has one parallel class removed. Indeed, the new lines partition the points, and duplicate old lines are impossible by the four-cycle exclusion. The usual parallel axiom also follows by counting. There are $(k^2-1)/(k-1)=k+1$ lines through each point. If the point is off a given line, exactly $k$ of these meet it, leaving one parallel. A new line cannot be an old line, since distinct members of one class have no common neighbor. There are noncollinear points since $k^2>k$. At $z=1$ and $k\ge17$, the theorem `projective_blocks` gives the unique-line property directly on the original neighborhoods.

The [further arithmetic draft](SquareRootIntervals.md) studies which divisors can actually occur. Its quadratic-form argument and the resulting closed intervals are outside the Lean audit.

## The spectrum is forced into at most three squares

For $k\ge17$ and $n>2k(k-1)$, [near_spectrum](SharpSpectrum.lean) shows that every adjacency eigenvalue $t$ satisfies
$$
 t^2\in\{k^2,k,k-z\}.
$$
Indeed let $v$ be an eigenvector. The two-step count at each point $i$ gives
$$
 (t^2-k)v_i+\sum_{j\in Z_i}v_j=\sum_{j\in P_i}v_j,
$$
where $P_i$ is the side containing $i$. If $t^2\ne k$, subtracting the identities within a class shows that $v$ is constant on the class. The left side then becomes $(t^2-k+z)v_i$. If $t^2\ne k-z$ as well, $v$ is constant on each side. Counting two-step walks at a vertex where $v_i\ne0$ gives $t^2=k^2$. The argument restricts the possible eigenvalues without requiring every listed square to occur.

## A forbidden interval of orders

For every $k\ge17$, [discrete_gap](SharpSpacing.lean) gives just three alternatives for $n$ under the square-root cutoff.
$$
 n=2k^2,\qquad n=2k^2-2,\qquad\text{or}\qquad n\le2k^2-2\lceil\sqrt k\rceil.
$$
For $n\le2k(k-1)$ the last bound is automatic. Otherwise put $a=k-z$. Then $z\mid k(k-1)$ implies $z\mid a(a-1)$. If $a\ge2$ then $z\le a(a-1)$, so $k=z+a\le a^2$. This proof needs no plane nonexistence results. For example, at degree 30 the only possible orders above 1788 are 1798 and 1800. The additional arithmetic draft gives a stronger proposed exclusion in that degree.

An extra [separately checked Lean corollary](experiments/PrimeSpacing.lean) replaces the last bound by $n\le 2k^2-k$ when $k$ or $k-1$ is prime. Indeed, if $z<k-1$ then $z$ is coprime to the prime factor and is a proper divisor of the other factor. Thus $2z\le k$. After building, run `lake env lean experiments/PrimeSpacing.lean` to reproduce the proof and its axiom check. The same file separately checks that the only orders above 1742 still possible from divisibility in degree 30 are 1744, 1746, 1750, 1752, 1760, 1770, 1798 and 1800. These additional declarations are outside the aggregate audit.

The theorem `factor_spacing` in the same file proves a more general exclusion. Suppose $k=ap$ or $k-1=ap$ for a prime $p$. Outside the top two orders,
$$
 n\le 2k^2-2\left\lceil\frac{k}{a+1}\right\rceil .
$$
For orders above $2k(k-1)$, let $m$ denote the other factor in $\{k,k-1\}$. Here $z<k-1$. If $p\mid z$ then $z\le(a-1)p$. Otherwise $z\mid am$, and the quotient is at least $a+1$ since $z<m$. Either way $(a+1)z\le ak$. The remaining smaller orders satisfy the bound immediately.

## A sharp arithmetic gap for prime powers on either side

The [independent Lean file](experiments/PowerSpacing.lean) proves an integer version. Let $P=p^m$ be a prime power, $k=P$ or $P+1$, and $w=\sqrt[3]P$. For $z\mid k(k-1)$ with $1\le z<k-1$, we obtain
$$
 k-z\ge w^2-w+1,
$$
except when $k=P$ is a square and $z=P-\sqrt P$. For each natural $h$ with $P\le h^3$, the formal theorem `power_spacing` proves the alternative of the displayed square exception or
$
 2(P+1)\le(h+1)(2k^2-n)
$
for graph orders $n<2k^2-2$ under the same degree and spectral assumptions. Take $h=\lceil\sqrt[3]P\rceil$ for the strongest integer bound. The real-root refinement below is a written argument. Run `lake env lean experiments/PowerSpacing.lean` after building. The [standalone audit](experiments/SpacingAxioms.txt) records this file and PrimeSpacing.

Thus for $k\ge17$ the same lower bound applies to half the order gap $k^2-n/2$ apart from the top two orders and that square exception. Orders at most $2k(k-1)$ satisfy the bound directly.

Put $\delta=-1$ for $k=P$ and $\delta=1$ for $k=P+1$. Write $z=rb$ with $r$ the full power of $p$ in $z$. Then $P=rs$ with $r,s$ powers of $p$, $b<s$, and $b\mid P+\delta$. Write $P=xq^2$ where $q=\min(r,s)$ and $x$ is integral. Set $a=k-z$.

**Case $r\le s$.** Write $(P+\delta)/b=q+u$, with $u\ge1$ since $z<P+\delta$. Then $q+u\mid xu^2+\delta$. If the latter vanishes then $x=u=1$ and $\delta=-1$, giving precisely the exception. Otherwise $q\le xu^2+1-u\le xu^3$, so $q^3\le Pu^3$ and $q/u\le w$. For $\delta=1$, $a=(P+1)/(1+q/u)$. For $\delta=-1$, $a=(P+q/u)/(1+q/u)$. Both are at least $(P+1)/(w+1)=w^2-w+1$.

**Case $s\le r$.** Write $b=q-u$ with $u\ge1$. Now $b\mid xu^2+\delta$. For $\delta=-1$, the vanishing case gives the same exception. Otherwise $q\le xu^2+u-1\le xu^3$, so $a=Pu/q\ge w^2$. For $\delta=1$, $b\le xu^2+1\le 2xu^3$ gives
$$
 b^3\le xu^2b^2+b^2\le xu^2(b^2+2ub)\le Pu^2.
$$
Hence $q/u=1+b/u\le1+w$, and $a=1+Pu/q\ge1+P/(1+w)>w^2-w+1$. 

When $P=y^3$ with $y$ a prime power and $k=P+1$, the divisor $z=y(y^2-y+1)$ attains the bound. This establishes sharpness for the arithmetic condition alone. Constructing graphs would require further work.
