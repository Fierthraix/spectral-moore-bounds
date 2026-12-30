# Equality at degree five

*Research draft. The arguments in this note have not been fully formalized or independently reviewed.*

The only extremizers for v(5,√5)=50 are incidence graphs of affine planes of order five with a parallel class deleted. We use the notation and local bounds of the sharp square-root note. Write s=√5, r=(5−s)/50, a=(s−1)/2 and ζ=exp(2πi/5).

Assume an extremizer is nonbipartite. A shortest odd cycle has length five, by the seven-cycle obstruction. In the five-cell calculation (2) take (a,b,t) there to be (−11,−4,1). Substitution gives
 0 ≤ 107.19−41.27w−48p−15u−13v.
In particular an edge lies on at most two five-cycles.

For each five-cycle C, the upper bound 25E−10(k−1)−10(s+1) on its principal sum in D is zero. Thus every two-step arc in any five-cycle has exactly one complementary three-step path. Also D has zero quadratic form on the indicator x of C, whence M(A+sI)x=0 and Rx=2·1. Every vertex lies at distance two from exactly two cycle vertices.

Use the sets Nᵢ and I(y) from the five-cycle Rayleigh test. Of the thirty far vertices let j have consecutive index pairs, and let P=30−j have nonconsecutive ones. Since ∑_{e∈C}wₑ=5+j, we have 0≤j≤5 and each consecutive pair occurs at most once among far vertices. Let Q count intersections of index sets over far edges, with multiplicity. For mₓ the number of five-cycles through x,
 Q=∑_{x∈C}mₓ−5−2j.
Indeed the cycle edges contribute five, the Nᵢ-to-far edges contribute two per consecutive pair, and the other edges outside the far subgraph contribute zero.

## A lower bound for Q

Give cycle and Nᵢ vertices the same values Uζⁱ and Vζⁱ as in the preceding note. Far vertices of type {i−1,i+1} get value ζⁱ, and those of type {i−2,i+2} get −gζⁱ. Write f for the resulting vector. Then
 |∑f|≤|2+a−g| min(j,5−j).
In fact the vector sums to zero at g=2+a, by the distance-two counts and (1+a)/a=2+a. Each of the j consecutive types occurs at most once.

As before the edge contribution between two nonconsecutive types is at least a minus √5 times their intersection size. Between the two types of vertices the contribution is at least −2g, and between two consecutive types it is at least −(1+a)g². For 1≤g≤2+a the total contribution from far edges is at least
 3a(P−j)/2 − 6gj − sQ.
Indeed the far subgraph is cubic. If it contains h edges joining two consecutive types, then 3j−2h edges are mixed and 3(P−j)/2+h join two nonconsecutive types. The coefficient of h in the bound is a+4g−(1+a)g²≥0.

The spectral inequality f*Af≤s‖f‖²+r|∑f|² therefore gives
 sQ ≥ a²(P+(2+a)gj)²/B − s(P+g²j)
      + 3a(P−j)/2 − 6gj − r(2+a−g)² min(j,5−j)²
with B=15(s−3/(s−a)). To check the first term, the two near layers contribute
 −5(s−a)U²+30UV−15sV²+2Va(P+(2+a)gj).
Take U=3V/(s−a) and V=a(P+(2+a)gj)/B.

| j | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| g | 1 | 1 | 3/2 | 2 | 2+a | 2+a |
| Lower bound for Q, rounded down | 9.27 | 8.66 | 8.43 | 9.19 | 12.67 | 18.63 |

These substitutions can be checked using 2.23606797<s<2.23606798. In particular, by integrality, Q>7.5+j/2 in every case.

## A contradictory upper bound on average

Let tₓ count edges incident at x on exactly two five-cycles. Then 2mₓ≤5+tₓ and mₓ≤5. Let L be the total number of five-cycles. Summing the numbers j over cycles gives ∑ₓtₓ since each edge on two cycles counts twice. Thus
 ∑_C Q = ∑ₓmₓ²−5L−2∑_C j
 ≤ (5/2)∑ₓmₓ + (5/2)∑ₓtₓ − 5L−2∑_C j
 = 7.5L + (1/2)∑_C j.
This contradicts the strict lower bound above. The graph is therefore bipartite, and the plane description follows.
