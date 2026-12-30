# Spectral Moore proof status

**Lean proves exact maxima for 18,952 distinct degrees.** For every listed \(k\) and every \(\sqrt{k-1}\le\theta\le\sqrt{k}\),
\[
v(k,\theta)=2\bigl(k(k-1)+1\bigr).
\]
Here \(v\) is the greatest order of a finite connected simple regular graph of degree \(k\) whose second largest adjacency eigenvalue, counted with multiplicity, is at most \(\theta\). Equality holds precisely for projective-plane incidence graphs of order parameter \(k-1\). The proof allows nonisomorphic planes of a given order.

This partially answers [Problem 5.1 of Cioabă, Koolen, Nozaki and Vermette](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14). It leaves the all-degree question open. Historical priority is unverified.

## Progress beyond the pinned snapshot

| Component | Verified result |
|---|---|
| Finite range | Lean verifies all 18,590 successes in the [earlier external survey](https://github.com/Fierthraix/spectral-moore-bounds/tree/98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd/MooreSurvey) and 354 more. The combined proof checks prime powers, complete divisor coverage and 330,860 exclusions. |
| Larger degrees | Direct Lean proofs at \(2^r+1\) for \(r=31,35,43,49,61,67,73,79\). The new exponents relative to the earlier 64-case proof are 35, 49, 67 and 73. |
| General criteria | Integral matrix lifting handles prime factors of arbitrary odd multiplicity. Removing shared prime powers from the class size gives stronger tests. Binary matrices bound the number of candidates and give sufficient conditions on both odd and even degrees. |
| Infinite sequence | Lean proves that along a strictly increasing sequence of degrees, for any varying thresholds in the interval, \((v(k,\theta)-2(k(k-1)+1))\log(k)/k\to0\). This is an approximation theorem without a claim of exact equality for infinitely many degrees. |

For example, if \(r\equiv131\pmod{432}\) and \(r,30r-1\) are prime, the maximum formula holds at \(k=30r\). At \(r=563\) it gives 570,510,422 vertices. For squarefree \(k=2^r+1\) with odd \(r\ge5\), the signed binary matrix of nullity \(d\) limits possible larger orders to \(2^d-1\). At \(r=35\) the only candidate class size is 843 and a quotient test at 6,793,147 excludes it.

## Audit and scope

The final count, attained maxima and optimality characterization are in `ArchiveProof/Combined.lean`. The asymptotic theorem is `MooreArithmetic.uniform_excess` in `StructuralMoore/ExcessLimit.lean`. The archive includes a proof guide, independent validators, pinned sources and replay logs. Import the degree and maximum-order columns as text in spreadsheets to preserve the largest integers.

Three layered kernel replays cover 204 local library modules and 14,603 logical declarations. Six compiler-only helpers were skipped. All 657 audited declarations use at most the three standard Lean axioms. No admissions, added project axioms or native decision shortcuts were used.

The Python classification of 78,725 eligible degrees through one million and the attribution of successes to each test are external. The other 59,781 eligible degrees remain inconclusive under these tests. No claim is made that they are all open in the literature.

The work stayed local. The public repository remains at `98b471bbaa7743332fe5f8a062c5cda8dd3dd3cd` and no Lean Pool submission changed.

