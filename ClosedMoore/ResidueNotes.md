# Degree 30 arithmetic audit

This is the exclusion step in the square-root case of [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). The arithmetic starts once the graph argument supplies [Data30](Semiplane.lean) and the cardinalities below.

Let $m=870+a=ab$ be the size of one side, with $b$ groups of size $a$. Write $N$ for the integer incidence matrix and $S,T$ for the group-sum matrices on its two sides. Write $J$ for the $b$ by $b$ all-ones matrix and put $C=J-I_b$. The group sums have integral right inverses. We use
$$
 N^TN=30I_m+S^TCS,\quad NN^T=30I_m+T^TCT,\quad
 SS^T=TT^T=aI_b.
$$
The alignment $T^TTN=NS^TS$ and the right inverses give the integral quotient $Q$ with
$$
 TN=QS,\qquad NS^T=T^TQ,\qquad Q^TQ=30I_b+aC.
$$
These identities also hold with the two sides exchanged and the incidence matrix transposed. Since $a\mid870$ and $1\le a\le30$, the table exhausts the cases with $a>1$. The remaining value $a=1$ gives order $1742$.

## Determinant of the quotient

Modulo 13 write $Q^TQ=d(I_b+cJ)$, where $d=30-a$ and $dc=a$. Its determinant $d^b(1+bc)$ must be a square because it equals $\det(Q)^2$. The three residues in [quotient_excludes](QuotientDet.lean) lie outside $\{0,1,3,4,9,10,12\}$.

| $a$ | $m$ | $b$ | $d$ | $c$ | Residue modulo 13 |
|---:|---:|---:|---:|---:|---:|
| 2 | 872 | 436 | 2 | 1 | 11 |
| 6 | 876 | 146 | 11 | 10 | 7 |
| 10 | 880 | 88 | 7 | 7 | 2 |

## Stacked matrices

Put $h=(m+b)/2$ and work modulo a prime $p$ dividing 30 exactly once. The [rank argument](RankLift.lean) gives
$$
 \operatorname{rank}\binom NS+\operatorname{rank}\binom{N^T}T\ge m+b.
$$
Indeed a vector killed by both $N,S$ modulo $p$ lifts to an integer vector $X$ with $SX=0$ exactly, using the right inverse of $S$. Then $Y=NX/p$ is integral with $TY=0$ and $N^TY=(30/p)X$. Reduction and division by the unit $30/p$ recover the original vector in the image of the second stack with bottom coordinate zero. The bottom coordinate of that stack is onto by the right inverse of $T$. Rank-nullity gives the inequality. Exchange sides if needed to make the first rank at least $h$.

For any symmetric matrix $D$ of size $2h$, an isotropic subspace of dimension at least $h$ forces $(-1)^h\det D$ to be a square. In a basis starting with $h$ vectors of that subspace, the upper-left block vanishes, so the signed determinant is the square of the off-diagonal block determinant. The basis change multiplies the determinant by a nonzero square. [Isotropic.lean](Isotropic.lean) proves this even for a singular form.

[Augment.lean](Augment.lean) gives two forms on the stacked space.

* **Direct.** The columns of $\binom NS$ are mutually orthogonal and isotropic under $\operatorname{diag}(I_m,-C)$. The required square is $(-1)^h(1-b)$.
* **Projected.** When $p\nmid a$, put $B=N-a^{-1}T^TQS$ and $Z=B+T^TS$. The identities give $TB=0$, $B^TN=0$ and $Z^TZ=aS^TS$. Stacking $Z$ over $S$ preserves the rank since the top block changes by a multiple of the bottom block. The form $\operatorname{diag}(I_m,-aI_b)$ now requires $(-1)^h(-a)^b$ to be a square.

The five signed residues in [residue_excludes](DegreeResidue.lean) are all nonsquares. The square sets modulo 3 and 5 are $\{0,1\}$ and $\{0,1,4\}$ respectively.

| $a$ | $m$ | $b$ | $h$ | $p$ | Form | Residue |
|---:|---:|---:|---:|---:|---|---:|
| 3 | 873 | 291 | 582 | 5 | Projected | 3 |
| 5 | 875 | 175 | 525 | 3 | Projected | 2 |
| 15 | 885 | 59 | 472 | 3 | Direct | 2 |
| 29 | 899 | 31 | 465 | 3 | Projected | 2 |
| 30 | 900 | 30 | 465 | 3 | Direct | 2 |

All eight exclusions use exact arithmetic. They require neither a projective completion of the larger candidates nor a classification of rational quadratic forms.
