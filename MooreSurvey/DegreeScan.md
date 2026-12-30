# A binary criterion for the square-root endpoint

[Problem 5.1 of Cioabă, Koolen, Nozaki and Vermette](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14) asks for $v(k,\sqrt{k})$. Assume $k\ge17$ and $q=k-1$ a prime power. The projective example on $2(kq+1)$ vertices attains the upper bound below $\sqrt{k}$ from $\sqrt q$ onwards. This note tests extension to the closed endpoint. It is a written consequence of the incidence reduction and determinant tests in the degree-30 project. The binary classification and scanner are written arguments with computational checks. A separate odd-degree family below is formalized in Lean. No priority claim is made.

## Three core tests

A larger order must have side size $n=kq+a=ab$ for some $2\le a\le k$ dividing $kq$. Use the same incidence, quotient, and group-sum identities as in degree 30 with $k$ in place of 30. The following quantities must be squares.

* **Quotient.** The determinant of $Q^TQ=(k-a)I_b+aJ_b$ is $(k-a)^{b-1}k^2$. Thus if $b$ is even, $k-a$ must be a square.
* **Direct.** For odd primes $\ell$ dividing $k$ exactly once, when $n+b=2h$ the signed determinant $(-1)^h(1-b)$ must be a square modulo $\ell$.
* **Projected.** With the same hypotheses and $\ell\nmid a$, $(-1)^h(-a)^b$ must be a square modulo $\ell$.

Zero passes the square test. For example $\ell\nmid a$ forces $b\equiv1\pmod\ell$, so the direct test is then inconclusive. An odd stack dimension disables both stack tests.

## Classification

The three tests exclude **all** $a>1$ exactly under the following conditions.

1. $k=2m$ with $m$ odd and squarefree, $q$ prime, and at least one prime dividing $m$ congruent to 3 modulo 4.
2. The binary matrix $L$ below is invertible.
3. For the one divisor $y$ selected below, $k-k/y$ is nonsquare.

Write $m=\prod_i p_i$. Use $[u]_i=0$ for quadratic residues and $1$ for nonresidues modulo $p_i$, only on units. All matrix calculations here are over $\mathbb F_2$. Put
$$
 C_{ij}=[p_j]_i\ (i\ne j),\quad C_{ii}=0,\quad d_i=[2]_i,\quad e_i=[-1]_i,\quad
 L=C^T+\operatorname{diag}(d+C\mathbf1).
$$
Solve $Lt=e$ and set $y=\prod_{t_i=1}p_i$. This checks the endpoint with one linear system and one integer square test after factoring $k$ and $q$. It does not assume infinitude of degrees meeting the conditions. Failure of a condition gives a parameter escaping these particular obstructions and does not guarantee a graph.

## Proof

If $k$ is odd, $q$ is a power of 2 at least 16 and $a=2$ has odd $b$ and odd stack dimension, so it passes. If $4\mid k$, $a=k$ gives zero quotient determinant, even $h$ and direct residue 1. For $k\equiv2\bmod4$, if an odd prime square $p^2$ divides $k$ or $q$, set $a=p^2$. Then $b$ and $h$ are odd. No prime dividing $k$ exactly once divides $a$. The direct residue is zero and the projected residue is a square. This proves the factorization requirement. For $a=k$ every applicable direct test has signed residue $-1$, and for $a=q$ every applicable projected test has signed residue $-1$. Thus these two candidates are excluded precisely when $e\ne0$.

For the remaining odd divisors $a=x\mid m$, write $m=xz$. Here $b=1+2zq$ is odd. For primes in $x$ the direct test uses $(-1)^{(x+1)/2}2z$, and for primes in $z$ the projected test uses $(-1)^{(x-1)/2}x$. If $v$ is the indicator of the primes in $x$, then $(x-1)/2\equiv e^Tv\bmod2$. Quadratic reciprocity gives $C_{ij}+C_{ji}=e_i e_j$ off the diagonal. The two residue bits at index $i$ therefore combine as
$$
 (Cv)_i+e_i(e^Tv)+v_i(e_i+d_i+(C\mathbf1)_i)=(Lv)_i .
$$
So a nonzero kernel vector is precisely an escaping odd $x>1$.

Suppose now $L$ is invertible. Every remaining even candidate has $a=2x$ for $m=xy$ and $y>1$, with $b=1+yq$ even. To pass the quotient test it needs $2x(y-1)$ square, or $y=1+2x u^2$ for an integer $u$, by squarefreeness of $x$. Apply the odd-divisor formula to $y$. At primes in $x$, $y\equiv 1$. At primes in $y$, $2x\equiv-u^{-2}$. Thus the bits for $y$ equal $(u\bmod2)e$. As $y>1$, $u$ is odd and $y$ is exactly the divisor selected by $Lt=e$. Conversely, if this divisor makes $k-k/y$ a square, $u$ is odd, hence $y\equiv3\bmod4$ and $4\mid b$. Now $h$ is even and the projected residue is a square. The direct residue $1-b\equiv y$ equals 1 modulo primes in $x$ and 0 modulo primes in $y$. This even candidate passes every core test.

## Two further tests

1. Apply $\det(I+UV)=\det(I+VU)$ to the incidence Gram matrix $kI_n+S^T(J-I)S$, with $SS^T=aI_b$. Factoring out $k$ gives
$$
 \det(N)^2=k^{n-b}\det(kI_b+a(J-I))=k^{n-b}(k-a)^{b-1}k^2.
$$
When $n-b$ is odd, $b$ must be odd, and $k$ has to be a square provided $k>a$. The factor $k-a=0$ gives no such test. For a modular certificate use a prime avoiding $k(k-a)$.
2. For odd $b$, put $h'=(b+1)/2$. The quotient $Q$ satisfies $Q^TQ=QQ^T=(k-a)I+aJ$. It commutes with $J$, by associativity and $a>0$. Its row and column sums are therefore the same integer $s$, with $s^2=(k-a)+ab$. A second stack test on $Q$, using one all-ones row and the scalar correction $a$, gives the residues $(-1)^{h'}(-a)$ and, when $\ell\nmid b$, $(-1)^{h'}(-b)$ at odd primes $\ell$ dividing $k-a$ exactly once. As before zero never excludes anything.


## A formally verified odd family

Let $r\ge7$, $r\equiv1\pmod6$, $r\not\equiv1\pmod7$ and $k=2^r+1=3p$ for a prime $p$. Then for every $\sqrt{k-1}\le\theta\le\sqrt k$,
$$
v(k,\theta)=2(k(k-1)+1).
$$
The result is conditional on the stated arithmetic properties for each degree. It does not require an infinitude assertion about primes of this shape.

Indeed $p\equiv1\pmod3$ from $2^6\equiv1\pmod9$, and $p\equiv3\pmod4$. For even $a$, an even $b$ would imply $2^r\mid a$ and hence $a=2^r$. All smaller even $a$ have odd $b$ and fail the incidence test over the rationals since $3$ divides $k$ exactly once. At $a=2^r$ the projected residue modulo 3 is $-1$.

An odd $a>1$ divides $3p$. For $a=p$ the projected test modulo 3 gives $-1$. For $a=k$ the direct test modulo 3 gives $-1$. For $a=3$ one has $b=1+p\,2^r\equiv1\pmod4$. Put $j=(r-1)/3$, so that $7\nmid j$. Then $k-3=2(8^j-1)\equiv14j\pmod{49}$. The quotient stack therefore applies at 7 and requires 3 to be a quadratic residue, which is false.

The formal theorem `SharpMoore.General.OddFamily.plateau` in `../general/OddFamily.lean` proves the entire family. Six instances are checked, the last two in `../general/OddLarge.lean`.

| Exponent | Prime $p$ | Degree $k$ | Maximum order |
| ---: | ---: | ---: | ---: |
| 7 | 43 | 129 | 33026 |
| 13 | 2731 | 8193 | 134234114 |
| 19 | 174763 | 524289 | 549756862466 |
| 31 | 715827883 | 2147483649 | 9223372041149743106 |
| 61 | 768614336404564651 | 2305843009213693953 | 10633823966279326987842142500670144514 |
| 79 | 201487636602438195784363 | 604462909807314587353089 | 730750818665451459101843625283961124457140977666 |

Lean 4.36.0 checked the proof with warnings treated as errors. The last three examples use Lucas certificates with bases 5, 3 and 3 respectively. Axiom inspection for the family, its six instances and the incidence determinant in `../general/ExtraDet.lean` returned only extensionality of propositions, classical choice and quotient soundness.

## Reproduction

Run `python -B DegreeScan.py 1000000 --detail 1034 1230` with ordinary Python 3.10+ and assertions enabled. Every eligible degree is checked both by exhaustive divisor scan and, for the core tests, independent binary elimination. Every excluded candidate for each successful degree gets a modular witness. All operations are exact.

| Maximum degree | Eligible | Core successes | Additional successes with both extensions available | Core with at least three odd primes |
| ---: | ---: | ---: | ---: | ---: |
| 1024 | 188 | 20 | 10 | 1 |
| 100000 | 9691 | 1341 | 778 | 570 |
| 1000000 | 78725 | 10901 | 7689 | 5475 |

The largest run produced 319404 candidate certificates, with largest modulus 499459. These counts describe the arithmetic tests. They are independent of whether individual maxima were previously known.

The first core successes beyond 1024 are 1034, 1070, 1094, 1118 and 1182. For $k=1034$, primes $(11,47)$ give rows $(11,01)$ in binary, $e=11$, $t=01$, $y=47$, and $k-k/y=1012$ nonsquare. The predicted maximum is $2136246$. For $k=1230$, primes $(3,5,41)$ give rows $(111,100,101)$, $e=100$, $t=010$, $y=5$, and $k-k/y=984$ nonsquare. The corresponding maximum is $3023342$.

For historical context see also [Gupta, §8](https://arxiv.org/pdf/2611.00591#page=15). No claim is made here of a new construction, or of solving the endpoint for every degree.

