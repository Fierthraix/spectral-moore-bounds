# Counting degrees with a small positive deficit

This is an all-integer result. It uses the maximum at the endpoint $\sqrt k$ in [Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). See [DegreeGap.lean](DegreeGap.lean) for the precise predicate on maxima and [LogFree.lean](LogFree.lean) for the conclusions.

For an integer $k\ge17$, write $v_k=v(k,\sqrt k)$ and $\Delta_k=2k^2-v_k$. For every positive integer $X$ and nonnegative integer $T$ we prove

$$
\#\{17\le k\le X:0<\Delta_k\le 2k/(T+2)\}
\le C X/(T+1)
$$

with an absolute constant $C$. The formal statement counts a degree when there exists an order that is greatest in the set of attainable orders and has the stated deficit. The inequality is uniform, including when $T$ depends on $X$. If $T(k)$ is any natural-valued function tending to infinity, the degrees satisfying $0<\Delta_k\le2k/(T(k)+2)$ have natural density zero. To get the latter assertion one can discard a fixed initial segment, use any fixed lower bound on the subsequent cutoffs, and then let that lower bound increase. Neither version requires monotonicity. The result allows the zero deficit and does not determine the density of degrees with a fixed positive fractional deficit.

## Geometry and the arithmetic coordinates

Set $K=k(k-1)$. Each counted maximum has order $2(K+a)$, with $h=k-a=\Delta_k/2$. The geometric completion in [Beyond.md](Beyond.md) rules out $h=1$ as a maximum and $h(h-1)=a$ when $h\ge2$. The graph tests give $a\mid K$, hence $h(h-1)=am$ for an integer $m\ge2$ and $h(h+1)\ge2k$. Also $a\ge(T+1)h$. Put $b=K/a+1$.

If $b$ is even the rational determinant test forces $h$ square. Each $h$ gives at most $\tau(h(h-1))\le12\sqrt h$ choices of $a$. This is the elementary fourth-power divisor estimate of [LogDivisors.lean](LogDivisors.lean). If $b$ is odd and $a$ even then $k$ is square. There are at most $\sqrt X$ such degrees, and any counted degree requires $X\ge(T+2)^2$ by $h^2\ge k$. Together these cases cost at most $13\lfloor X/(T+2)\rfloor$ by [LogEven.lean](LogEven.lean).

For $a,b$ odd, split $m=uv$ with $u\mid h$, $v\mid h-1$. Write $h=ux$, $h-1=vy$. Then

$$ux-vy=1,\quad a=xy,\quad k=x(u+y),\quad b=(x+v)(u+y)+1.$$

The integer $w=\lfloor (h-1)/m\rfloor=\lfloor y/u\rfloor$ is at least $T+1$ and $uv w^2\le X$. The bounds $y<(w+1)u$, $x\le(w+1)v$ follow directly. The triple $(u,v,w)$ determines $h$ by the two congruences and a half-open interval of length $uv$, and hence determines $k$. This observation alone gives the explicit bound $2X(1+\log X)/(T+1)$ of [AllDegrees.lean](AllDegrees.lean).

## Three simultaneous restrictions

Put $e=(-1)^{(K+a+b)/2}$ and $n=(-1)^{(b+1)/2}$. At each prime $p\ge5$, [Grid.lean](Grid.lean) gives the following squares modulo $p$, allowing zero.

| Exact prime factor | Required square |
| --- | --- |
| $p\parallel u$ | $-nxy$ |
| $p\parallel x$ | $e y(u+y)$ |
| $p\parallel u+y$ | $-e xy$ |

The three failures are disjoint. Each one occurs on exactly $p^2(p-1)^3/2$ determinant-one matrices modulo $p^2$. For example in the first failure, $u$ has $p-1$ choices, $y$ has $p(p-1)$ unit choices, precisely half the unit $x$ work and $v$ is determined. The other cases are checked in [DetCount.lean](DetCount.lean).

Choose the shorter first coordinate among the two rows $(u,y),(v,x)$ and call this row $(r,s)$. With its orientation fixed, the other row equals a Bézout solution plus $t(r,s)$, with $t$ the quotient of the first coordinates. A rectangular count may include invalid base rows. To define local tests there, retain a seed if it gives the right determinant modulo $p^2$, otherwise choose a local completion if possible, and count no failure if there is none. The sum over a full period of $t$ is independent of the seed. It enumerates all completions exactly once whenever one exists. Consequently the normalized complete mean on the padded box is $3(p-1)^3/(2p^4)$ with denominator $p^6$. This normalization matters for the sieve. See [DetParam.lean](DetParam.lean) and [DetMean.lean](DetMean.lean).

## Summing the boxes

Use dyadic indices $i\le j$ for the two first coordinates in increasing order and $l$ for $w$. Then $i+j+2l\le\lfloor\log_2 X\rfloor$, $T<2^{l+1}$. The three lengths for $r,s,t$ are $2^{i+1},2^{i+l+2},2^{j-i+1}$. Write $m_0=\min(i,j-i)$ and $D=2^{\lfloor m_0/100\rfloor}$. The sieve uses primes from 5 through $2^{\lfloor m_0/2000\rfloor}$.

The finite square weight of [Density.md](Density.md), CRT and the three-dimensional period estimate bound the surviving fraction by $1/H+6D^6/2^{m_0}$, where $H$ is the truncated sieve mass. Period averaging is done in $t$ first, so a seed depending on the base coordinates creates no extra assumption. The local product and first-moment truncation in [LogWeights.lean](LogWeights.lean) and [LogNumerics.lean](LogNumerics.lean) bound the fraction by $O((1+m_0)^{-3/2})$. Four sign pairs and two orientations cost a constant. The degree is recovered in [LogRecovery.lean](LogRecovery.lean).

At fixed $i+j$, each value of $\min(i,j-i)$ occurs at most twice. The resulting series converges. Summing $2^{i+j+l}$ with that saving over $i+j$ gives $O(X/2^l)$ for each $l$. The last geometric sum gives $O(X/(T+1))$ by [LogBoxes.lean](LogBoxes.lean). No numerical survey enters the argument.
