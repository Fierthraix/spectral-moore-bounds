# Linear excess, primitive triples and a bound of 4.9 per million

The [original question](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14) asks for the maximum $v_k=v(k,\sqrt k)$ at every degree $k\ge3$. Here we count **integer degrees**, taking $k\ge17$. The existence of the maximum, using a clique for the lower witness, is [sorted_maximum](TypicalTop.lean).

## Results

Write $K=k(k-1)$ and $U=2k^2$. For any fixed positive integer $F$, outside a set of natural density zero, at least one of the following holds.

1. $v_k=U$, an affine plane of order $k$ exists, and $k\equiv0,3\bmod4$.
2. $v_k<2K+2k/F$.
3. $k\equiv3\bmod4$, $v_k=2(K+a)$ with $1\le a<k-1$ and $Fa\ge k$, and there are positive integers $s,t,n,x$ satisfying
   $$s^2+t^2=n^2,\quad (s,t)=1,\quad 4\mid s,\quad t,n\text{ odd},\quad t>1,$$
   $$k=xn^2,\quad a=xt^2,\quad x\equiv3\pmod4,\quad s^2x\equiv1\pmod{t^2}.$$

The precise statement is [Typical.lean](Typical.lean). In particular, the second alternative holds for almost all degrees $k\equiv1,2\bmod4$. Every fixed real $\epsilon>0$ can be handled by taking $F>2/\epsilon$. The exceptional set may depend on $F$. This argument allows a positive excess that is sublinear in $k$.

For each fixed nonnegative integer $T$, count $E(X,T)$ degrees from 17 to $X$ with $0< U-v_k \le 2k/(T+2)$. [TypicalDensity.lean](TypicalDensity.lean) proves
$$
\limsup_{X\to\infty} E(X,T)/X
\le\min\left(\frac{49}{10^7},\ \frac{64}{1350(T+1)^{7/2}}\right).
$$
The first bound at $T=0$ is 4.9 per million in upper natural density. Neither number is a measured frequency. [AllDegrees.md](AllDegrees.md) gives a separate uniform finite-$X$ bound with a slower decay in $T$.

## Where the exceptional degrees go

The graph reduction above $2K$ gives an order $2(K+a)$ with $1\le a\le k$, $a\mid K$, $b=1+K/a$. The order with $a=k-1$ always extends to the top. At the top the necessary congruence at an odd prime dividing $k$ exactly once forces $-1$ square when $k\equiv1,2\bmod4$. Integers avoiding exact multiplicity one at every prime $3\bmod4$ have density zero, by CRT and divergence of the reciprocal sum. See [TypicalTop.lean](TypicalTop.lean).

Suppose $1\le a<k-1$ and $Fa\ge k$. If $a$ or $b$ is even the square tests give a density-zero set. The only substantial count here is when $h=k-a$ is square. The elementary bound $\tau(m)\ll m^{1/8}$ gives $O(X^{3/4})$ choices of $h,a$ by $a\mid h(h-1)$. See [EvenSparse.lean](EvenSparse.lean) and [WideEven.lean](WideEven.lean).

For odd $a,b$ use the positive grid $ux-vy=1$, $a=xy$, $k=x(u+y)$ of [AllDegrees.md](AllDegrees.md). First suppose $a\ge h$. The uniform deficit bound discards all but bounded $\lfloor y/u\rfloor$ at arbitrarily small upper density. When $a\le h$, we have $uv\le FX$ and both slopes are bounded above. The same dyadic argument now works with third exponent zero and the enlarged scale $FX$. In both cases the summable tail in [TailBoxes.lean](TailBoxes.lean) removes the boxes where both the smaller first coordinate and the ratio between first coordinates are large. Comparable first coordinates are covered by the [Euclidean argument](Euclidean.md). This leaves just the bounded pairs $(x,v)$ or $(y,u)$. The order of limits is implemented in [TypicalCover.lean](TypicalCover.lean) and [atypical_zero](TypicalDensity.lean).

## The fixed pairs

Write $\eta=(-1)^{(b+1)/2}$ and $\sigma=(-1)^{(K+a+b)/2}$. At an exact prime factor of $x$, the graph tests give two squares, $\eta u y$ and $\sigma y(u+y)$. The first follows from the second quotient test together with $vy\equiv -1$ and is additional to the three conditions used for counting. See [FixedLocal.lean](FixedLocal.lean).

For a fixed nonsquare integer there is a reduced residue class containing only nonresidue primes above a fixed bound. This follows from quadratic reciprocity. Avoiding all of these primes to exact exponent one has density zero. The same holds for a nonconstant positive affine expression in the degree. The formal details appear in [SignedAP.lean](SignedAP.lean), [FixedVariance.lean](FixedVariance.lean) and [FixedDensity.lean](FixedDensity.lean).

* For fixed $(x,v)$, use the primes dividing $vk+x=x(x+v)u$ and $k$ to exact exponent one. Apart from density zero, $\eta xv$ and $\sigma x(x+v)$ are integer squares. Thus both signs are positive, and $x,v,x+v$ are squares by coprimality. The oddness of $x$ forces $v$ to be an even square, so $h=vy+1$ is odd. Now $b-a=2h+uv\equiv2\bmod4$, whereas both signs positive require $a,b\equiv3\bmod4$. This rules out this case.
* For fixed $(y,u)$, exact prime factors of $k$ beyond $u+y$ give the two tests at $x$. Thus $\eta uy$ and $\sigma y(u+y)$ are integer squares apart from density zero. Again both signs are positive. By coprimality $u=s^2,y=t^2,u+y=n^2$. The grid determinant and parities now give exactly alternative 3. [FixedPairs.lean](FixedPairs.lean) includes the proof that $4\mid s$ and $t>1$.

## The series

Every degree counted by $E(X,T)$ has $a\ge k/2$, so apply the classification with $F=2$. The top order is excluded by definition of the count. In alternative 3 write $s=2de,t=d^2-e^2,n=d^2+e^2$ with $d>e>0$ coprime of opposite parity. The gap condition implies $4(T+1)d^2e^2\le(d^2-e^2)^2$. The three constraints
$$k\equiv3\pmod4,\quad n^2\mid k,\quad k\equiv1\pmod{t^2}$$
give a single progression modulo $4(nt)^2$. Truncate the parameters and bound the discarded large squares dividing $k$ by summing multiples. This gives

$$
\limsup_{X\to\infty}\frac{E(X,T)}X
\le
\sum_{d,e} \frac{1}{4(d^4-e^4)^2}
$$

over the indicated pairs. See [FixedEuclid.lean](FixedEuclid.lean) and [FixedProgressions.lean](FixedProgressions.lean). The sum is a union bound and does not assert that any of these orders is realized.

[FixedSeries.lean](FixedSeries.lean) bounds the first eight rows at $T=0$ by $475/10^8$ by exact rational evaluation in the kernel. The rest is bounded by telescoping. The power saving in $T$ uses $d\ge2e\sqrt{T+1}$ and $d^4-e^4\ge15d^4/16$.

## All arithmetic triples, with no ratio cutoff

Let $A$ be the set of integers $k$ admitting the parameters in alternative 3, with the inequality $Fa\ge k$ removed and with no graph existence requirement. Its natural density $c$ exists, and
$$0.001184925\le c\le 0.001184935.$$
For each primitive triple this is the same CRT progression as above. Conversely, any positive integer in that progression has the required form. Count the union without multiplicity. The progression from $(s,t,n)=(4,3,5)$ alone has density $1/900$.

[FullAP.lean](FullAP.lean) treats congruence intersections and unions. The upper bound charges each new progression only for degrees outside the leading progressions, then uses a convergent series with exact initial rational evaluation and a telescoping tail in [FullSeries.lean](FullSeries.lean). The square-divisor estimate in [FullTriples.lean](FullTriples.lean) controls the difference between the finite unions and the full arithmetic set. For the lower bound, [FullBracket.lean](FullBracket.lean) uses the first two terms of inclusion-exclusion through $d=20$. At multiplicity $m$ this contributes $(3m-m^2)/2$, which is at most the indicator of a nonempty union. Each rational certificate is evaluated by the Lean kernel.

[FullExcess.lean](FullExcess.lean) transfers the upper bound to non-top maxima with $v_k\ge 2K+2k/F$ for every fixed positive integer $F$. Only the upper bound transfers.
