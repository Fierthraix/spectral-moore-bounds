# Exact intervals below √k and further exact values at √k

*Research draft. The arguments in this note have not been fully formalized or independently reviewed.*

Use the notation of [the sharp square-root bound](SharpRoot.md), in particular s=√k and K=k(k−1). We show that for every k≥17, any connected simple k-regular graph with λ₂≤s and order n>2K is the incidence graph of an elliptic semiplane of order k−1, including projective planes. In particular,

* If k−1 is a prime power, then v(k,θ)=2(K+1) throughout √(k−1)≤θ<√k.
* The same formula holds **including the upper endpoint** in 30 additional degrees up to 1024, given below. None of these degrees is a prime power.
* If no affine plane of order k exists, then v(k,√k)≤2(k²−c) where c=⌈(√(8k+1)−1)/2⌉. The arithmetic test below often gives more.

These are further answers to [Cioabă et al., Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). The geometry and arithmetic used after forcing bipartiteness are classical. For background see [Baker on elliptic semiplanes](https://doi.org/10.1016/0097-3165(78)90082-1) and the [Bose–Connor conditions for group-divisible designs](https://riccota2023.math.uniri.hr/wp-content/uploads/2023/07/L2_HasseMinkowski-Jun23.pdf#page=18).

## The extended bipartite range

Write n=2K+u with u≥1, so d=u−2k in the preceding notation. Now E<(k+s)/2. A triangle has diagonal entries in D at most E−2 and off-diagonals at most E−k+1−s, so their sum over the three-by-three principal submatrix is at most 9E−6(k+s)<0. The same four-cycle argument as before applies. Thus the girth is at least five. The local bound (1) and the arguments excluding shortest odd cycles of length at least seven remain valid. In particular for every edge
 w < 2k + 4k/(s−1) − su/(s−1).
The five-set coverage inequality would give
 K+5 < 10k + 20k/(s−1) − (5s/(s−1)−2)u.
At u=1, subtracting the right side from the left gives
 k²−11k+8−(20k−5)/(s−1).
This is positive at k=17 and increases thereafter, since (20k−5)/(s−1)=20s+20+15/(s−1). Thus a five-cycle is impossible as well.

## The incidence structure

Apply the bipartite proof from the [previous note](SharpSmall.md) with m=n/2>K. We obtain m=K+a where 1≤a≤k and a divides K. Both points and lines are partitioned into b=m/a groups of size a. Two distinct points have a unique common line if in different groups, and no common line if in the same group. Dually the same holds for lines. This is the elliptic semiplane description. Conversely these incidences give connected graphs with λ₂≤s by computing NNᵀ for the incidence matrix N.

If a=1 the structure is a projective plane of order k−1 and λ₂=√(k−1). If a>1 then λ₂=√k since a difference of two coordinate vectors within one group is an eigenvector of NNᵀ of eigenvalue k. This proves the asserted interval of exact values using the projective plane over a finite field of size k−1.

Write H and H′ for the matrices recording membership in the same point group and the same line group respectively, including the diagonal. Then
 NNᵀ=kI+J−H,     NᵀN=kI+J−H′.
Multiplying by N shows HN=NH′. Thus each block of N on two groups has constant row and column sums, either zero or one. Put Qᵢⱼ equal to this sum in the corresponding block. Then
 QQᵀ=(k−a)I+aJ.
Indeed a pair of point groups has a groups of lines in common, by counting all a² pairs of points. Hence the zero-one matrix Z=J−Q has constant row and column sums b−k and
 ZZᵀ=(k−a)I+λJ,     λ=b−2k+a=(k−a)(k−a−1)/a.

Here are the classical completions for the small values of λ. The case a=k gives an affine plane by the [previous note](SharpSmall.md). For a=k−1, one has b=k+1 and Z a permutation matrix. Relabel the groups to make Z=I. Adjoin a new point p, new points yⱼ, a new line L through the yⱼ, and lines Lᵢ through p,yᵢ and all points of group i. Add yⱼ to every old line of group j. This is a projective plane of order k, since any two points have exactly one common line and every line now has k+1 points. For λ=1 write h=k−a, giving k=h², b=k+h+1. Adjoin one new point per line group, incident with the old lines of that group, and one new line per point group, incident with the old points of that group. Use Z as the incidence matrix between the new lines and points. Each new line has a+h+1=k+1 points and each pair of points has exactly one common line, again a projective plane of order k. Any such plane gives an affine plane by deleting a line and its points.

Consequently, in the absence of a plane of order k we have λ≥2. This implies (k−a)(k−a+1)≥2k, giving the stated gap.

## An elementary arithmetic obstruction

On the rational vector space of coordinate sum zero in ℚᴬ, take the squared Euclidean norm and let L be the orthogonal sum of B copies of this form. Its rank is t=B(A−1). Use the following test for the existence of a rational invertible map taking L to zL, where z is a positive integer.

* For odd t, z must be a square, by determinants.
* For even t and each odd prime p dividing z to odd exponent e, write z=pᵉz₀, A=pᵛA₀ with z₀ and A₀ prime to p. Let D=A₀ if v is even, and D=−z₀A₀ if v is odd. Then (−1)^{t/2}Dᴮ must be a square modulo p.

For the second assertion, L⊕(−zL) has a totally isotropic rational subspace of dimension t given by the graph of the map, ordering the coordinates appropriately. By scaling the second summand assume e=1. We claim that the form is rationally equivalent to U⊕pV, both blocks integral of dimension t and nonsingular modulo p, with det U equal to Dᴮ up to a square modulo p.

If p does not divide A, use the basis of differences of the first A−1 coordinates with the last. The Gram matrix is I+J of determinant A. Otherwise split each copy in L into the sum-zero form on the first A−1 coordinates and the orthogonal vector (1,…,1,−(A−1)) of norm squared A(A−1). The first part has determinant A−1, a unit. In the remaining one-dimensional forms of both summands remove even powers of p by rational rescaling. If v is even, the unit block per copy has determinant (A−1)²A₀. If v is odd, the unit block contains the one-dimensional contribution from the second summand, giving determinant −(A−1)²z₀A₀. This proves the claim.

Intersect the isotropic subspace with the integer lattice. The intersection is a saturated subgroup of rank t and hence reduces to dimension t modulo p. Its projection to U is totally isotropic. The kernel projects to a totally isotropic subspace of V, since for lifts whose U coordinates are multiples of p one can divide the vanishing quadratic form by p and reduce again. Both dimensions are at most t/2, so each equals t/2. In a basis beginning with this subspace, U has block matrix [[0,C],[Cᵀ,*]] and determinant (−1)^{t/2}det(C)². This proves the test.

Apply it for the following parameter triples (z,A,B).

1. Use (k,a,b) on vectors with zero sum in each group. The permutation and zero blocks of N preserve this space, and NᵀN acts there as kI.
2. If a<k, use (k−a,b,1) on sum-zero vectors for Q.
3. If a=k, use (k,k²+k+1,1) for the completion to a projective plane of order k. The affine plane completes by adjoining the points at infinity of its parallel classes and their common line.

## Exact values for degrees outside the prime powers

For k=30 all possible a>1 fail. At a=2,6,10 the second test has odd rank and 30−a is nonsquare. At a=3,5,15,29 the first test fails modulo 5,3,3,3 respectively. At a=30 the third test fails modulo 3. Thus
 v(30,θ)=1742 for √29≤θ≤√30.

The [companion script](experiments/SquareRootIntervals.py) applies exactly these tests to multiples ab=K+a with 2≤a≤k, and checks that k−1 is a prime power. Up to degree 1024 the following degrees pass the resulting sufficient criterion for v(k,θ)=2(K+1) over the **closed** interval √(k−1)≤θ≤√k.

30, 129, 138, 174, 182, 230, 278, 282, 318, 374, 422, 434, 462, 510, 602, 614, 618, 654, 662, 758, 762, 770, 798, 822, 830, 854, 858, 938, 942, 998.

For even B, the factor Dᴮ is always a square, but the sign (−1)^{t/2} must still be tested. For example, when k=129 and a=128, B=130 gives t/2=8255. At p=3 the sign alone excludes this possibility. For k=798 and a=14, B=45430 gives the same obstruction.

## A parameter family beyond the finite table

The same obstructions give a simple criterion with no upper limit on the degree. Let $p\ge11$ be a prime with $p\equiv3\pmod8$. Suppose $2p-1$ is also prime, and $2p-2$ is not a square. Then for $k=2p$ the argument above gives
$$
 v(k,\theta)=2(k^2-k+1)\qquad\big(\sqrt{k-1}\le\theta\le\sqrt k\big).
$$
This is a conditional family. We do not know whether infinitely many such pairs of primes exist.

Indeed $a$ divides $2p(2p-1)$ and is at most $2p$, so the only candidates besides one are $2,p,2p-1,2p$. Apply the three tests above.

* At $a=2$, the second test has odd rank $p(2p-1)$ and multiplier $2p-2$, excluded by hypothesis.
* At $a=p$, the first test has $B=4p-1$ odd, rank $B(p-1)\equiv 2\pmod4$ and $D=-2$ at the prime $p$. The required square class is $2$, a nonsquare modulo a prime congruent to three modulo eight.
* At $a=2p-1$, the first test has $B=2p+1$ odd, rank $(2p+1)(2p-2)$ divisible by four, and $D=2p-1\equiv-1\pmod p$. This also fails.
* At $a=2p$, the third test has rank $2p(2p+1)\equiv2\pmod4$ and $D=k^2+k+1\equiv1\pmod p$. Again the required square class is $-1$, impossible.

The lower bound is the field construction at $q=2p-1$. The first qualifying $p$ is 139, giving degree 278 and order 154014. The companion program finds 173 such parameters with $p<50000$ and checks each against the general arithmetic filter. This is only a consistency check on the written argument.

## A second criterion including degree 30

Take primes $p<r$ with $p\equiv3$ and $r\equiv5$ modulo eight. Suppose $q=2pr-1$ is prime and put $k=2pr$. The same closed interval formula follows.

Indeed the possible divisors $a>1$ are $2,p,r,2p,2r,pr,q,k$. For $2,2p,2r$ the second test has odd rank. The multipliers $k-2$ and $k-2p$ are respectively 12 and 8 modulo 16, and $k-2r$ contains $r$ exactly once.

For $a=p,r,pr$, the first test has odd $B$, so the sign is $(-1)^{(a-1)/2}$. At $a=p$ the required residues are $2r$ modulo $p$ and $-p$ modulo $r$. At $a=r$ they are $r$ modulo $p$ and $-2p$ modulo $r$. In each pair the two Legendre symbols are opposite by quadratic reciprocity, since $r\equiv1$ modulo four and 2 is a nonsquare at both primes. For $a=pr$ the sign is negative and the residue at $r$ is $2p^2$, a nonsquare. For $a=q$ the first test at $p$ requires $-1$ to be a square. At $a=k$ the third test has the same obstruction. Only $a=1$ remains, attained by the field of order $q$. This criterion imposes no conjecture on the distribution of prime triples.

## Degree 30 using only finite-field linear algebra and determinants

This is a shorter written route to the same proposed endpoint. Use the incidence description above. Now the side size is $m=ab=870+a$. The [separate Lean check](experiments/PrimeSpacing.lean) leaves precisely $a=2,3,5,6,10,15,29,30$ to exclude above order 1742.

For $a=2,6,10$, the quotient matrix $Q$ acts between the two sum-zero spaces of dimension $b-1=870/a$, which is odd. Its squared norm multiplier $30-a$ must therefore be a rational square by taking determinants in corresponding bases. None of $28,24,20$ is a square.

For the remaining cases let $S$ sum the coordinates in each of the $b$ groups and $L=\ker S$. Use the analogous spaces on both sides. The incidence matrix $N$ and its transpose preserve these spaces by the block description. Over the field of $\ell$ elements, for $\ell=3$ or 5, at least one of their restrictions to $L$ has rank at least $t/2$, where $t=b(a-1)$. To see this, lift a kernel vector of the restriction of $N$ to an integer vector $X$ of exact zero group sums by adjusting one entry per group. Then $Y=NX/\ell$ is integral with zero group sums, and $N^TY=(30/\ell)X$. Since $30/\ell$ is a unit modulo $\ell$, the kernel is contained in the image of the reverse restriction. Choose the direction of larger rank.

In an even-dimensional nonsingular symmetric space of dimension $2h$, a totally isotropic subspace of dimension at least $h$ forces $(-1)^h$ times the determinant to be a square. Indeed extend a basis of $h$ such vectors to a basis of the space. The Gram matrix has zero upper-left block, giving determinant $(-1)^h$ times a squared determinant.

For $(a,\ell)=(3,5),(5,3),(29,3)$, $N(L)$ is totally isotropic in $L$ because $N^TN=30I+J-S^TS$. The determinant of the dot product on $L$ in the difference basis is $a^b$. The signed determinant modulo $\ell$ is respectively 3, 2 and 2, all nonsquares in their fields.

For $a=15,30$ take $\ell=3$ and send all vectors $x$ to $(Nx,Sx)$ with ambient form $\operatorname{diag}(I_m,I_b-J_b)$. The same identity shows that the image is totally isotropic. Projection onto the last $b$ coordinates is onto, and its kernel in the image has dimension at least $t/2$. Thus the image has dimension at least $b+t/2=(m+b)/2$. At $a=15$, $m=885,b=59$ give signed determinant $(-1)^{472}(1-59)\equiv2$ modulo 3. At $a=30$, $m=900,b=30$ give $(-1)^{465}(1-30)\equiv2$ as well. These contradictions finish the exclusions without a projective completion.
