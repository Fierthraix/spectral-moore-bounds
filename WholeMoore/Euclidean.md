# The Euclidean reduction for spectral Moore boxes

This note explains how the three local restrictions in [AllDegrees.md](AllDegrees.md) control boxes with comparable first coordinates. The final theorem is [Euclid.balanced](EucBalance.lean).

## What is counted

Let \(Y\ge1\) be a fixed integer. Count degrees \(1\le k\le X\) admitting a grid with
\[
 ux-vy=1,\qquad k=x(u+y),\qquad u+v\le Y\lfloor\sqrt X\rfloor,
 \qquad y\le Yu,\quad x\le Yv.
\]
The four entries are positive. The grid includes the arithmetic tests from the graph reduction. The theorem [Euclid.balanced](EucBalance.lean) says that the count is \(o_Y(X)\). No lower bound on either slope is needed. A union bound throughout permits several grids for a single degree.

The local input is [EucSparse](EucSparse.lean). For two fixed signs, apply the three modular tests to the **original** grid after undoing any finite sequence of Euclidean divisions. For any \(\delta>0\), there is a power of two \(L\ge2\) such that a box of side lengths \(U,V,W\ge L\) in the two base entries and the integral row parameter has at most \(\delta UVW\) sifted triples. This holds uniformly in the sequence and row orientation. Indeed, every inverse step adds a multiple of one row to the other, a determinant-preserving bijection modulo \(p^2\). On primitive base rows the parameter runs once through the completions per period, and other residue rows have zero forbidden weight. The mean remains \(3(p-1)^3/(2p^4)\). The original degree is recovered only after reversing the divisions. See [EucPull](EucPull.lean), [EucMean](EucMean.lean) and [EucPoints](EucPoints.lean).

## The slope check

At a node sort the rows by the first coordinate and denote them by \((r,s),(a,b)\), with \(1\le r\le a\). Keep the orientation separately, so that \(rb-as=\sigma\in\{-1,1\}\). Require \(0\le s\le Yr,\ 0\le b\le Ya\), with zero permitted only in a row whose first coordinate is one. If \(r\ge2\), write \(a=tr+z\), with \(1\le z<r\) because \((r,a)=1\). The proposed remainder \(w=b-ts\) satisfies
\[
                     rw=zs+\sigma.
\]
Since \(z,s\ge1\), this is nonnegative. Equality forces \(z=s=1\). Also \(rw\le rYz+1\), so integrality and \(r\ge2\) imply \(w\le Yz\). Thus subtraction in the natural numbers is exact, and \((z,w),(r,s)\) are legal rows with the opposite orientation. The previous larger row is exactly their sum with coefficients \(1,t\). The proof in [EucStep](EucStep.lean) uses these inequalities before rewriting the natural subtraction. In particular, a zero in the new second column causes termination at the next node.

## Two counting estimates

With a fixed inverse path the sorted first coordinates determine the second column up to integral multiples of the first. The allowable interval for one slope has length \(Y\), giving at most \(Y+1\) choices. Thus \(r\le A,\ a\le B\) costs at most \(AB(Y+1)\) degrees. The [crude bound](EucTrivial.lean) also covers the zero case, by first adding the first column to the second and then undoing that addition.

Given \(\varepsilon>0\), choose an integer \(J>4(Y+1)/\varepsilon\). Take \(L\) from the local input with \(\delta=\varepsilon/(16YJ)\), and set \(R=\max(L^2,LJ)\). For \(a\le M,\ M\ge R\), the exit condition \(r=1\) or \(\lfloor a/r\rfloor\ge L\) costs at most \(\varepsilon M^2/(2L)\). Indeed \(r\le M/(LJ)\) costs at most \(\varepsilon M^2/(4L)\) by the crude bound. Otherwise \(1<r\le U=\lfloor M/L\rfloor\), all entries are positive, and \(a/r<LJ\). The two base entries and quotient belong to a box of lengths \(2U,2YU,LJ\), all at least \(L\). The local estimate costs at most \(4YJ\delta M^2/L\), giving the other half. See [EucExit](EucExit.lean) and [EucEarly](EucEarly.lean).

## Summing the tree

Write \(N=Y\lfloor\sqrt X\rfloor\). A node carries \(ca+dr\le N\), \(1\le d\le c\), starting at \(c=d=1\). At a nonterminal node,
\[
          ca+dr=(tc+d)r+cz.
\]
Each child with \(1\le t<L\) therefore has coefficients \((tc+d,c)\), with first coefficient at most \(Lc\). For \(P(c,d)=1/[c(c+d)]\), telescoping gives
\[
 \sum_{t=1}^{L-1}P(tc+d,c)=P(c,d)-\frac1{c(Lc+d)}
                       \le (1-1/L)P(c,d).
\]
The subtracted term is at least \(1/(2Lc^2)\). It pays for the exit estimate with \(M=\lfloor N/c\rfloor\), after multiplication by \(\varepsilon N^2\).

Consequently a node costs at most
\[
   [\varepsilon+2(Y+1)(1-1/L)^m]\,N^2P(c,d)
                    \qquad\text{if }RL^mc\le N.
\]
At depth zero this follows from the crude bound and \(1/c^2\le2P(c,d)\). The displayed identity pays for the \(\varepsilon\) term at the next induction step, while the inequality contracts the remaining term. The size condition passes to all children. These are precisely [EucPotential](EucPotential.lean), [EucCrude](EucCrude.lean) and [EucIter](EucIter.lean). At the root there are two orientations and four sign choices, and \(P(1,1)=1/2\). Divide by \(X\), take \(m\) large with \(\varepsilon,Y,L\) fixed, take \(X\) sufficiently large, and then let \(\varepsilon\) tend to zero.

## Use in the graph proof

[SplitGaps](SplitGaps.lean) reduces the short positive deficits, after removing its even case, stricter cutoff and sieve tail, to finitely many fixed rows or a box as above with \(Y=2^{M+3}(T+2)\). [WideSplit](WideSplit.lean) handles \(a\le k-a,\ k\le Fa\) for fixed positive \(F\) and odd class parameters. The tail uses third exponent zero at scale \(FX\). The remaining comparable case has \(Y=2^{M+3}(4F+2)\), with the same \(X\) in the square root. Both reductions retain the maximizing order on their residual witnesses. Their additional lower slope inequalities can be dropped on applying Euclid.balanced. First choose the fixed cutoffs needed to make the discarded tails small, then apply the fixed-\(Y\) result. The argument alone provides no uniform limit at a growing cutoff.
