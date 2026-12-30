# Sharp spectral Moore bound at √k

**Research draft.** The upper bound for k ≥ 9 is [verified separately in Lean](SharpRoot.md). The [affine completion](SharpCompletion.lean) for k ≥ 9 is also formalized. A [rational interval checker](experiments/SmallCheck.py) tests the numerical substitutions for the remaining cases and the [degree five equality argument](SquareRootEqualityFive.md). Their geometric arguments require further review.

Let v(k,t) be the maximum order of a connected simple k-regular graph with second adjacency eigenvalue at most t. We obtain

**v(k,√k) ≤ 2k² for every k ≥ 5.**

In these degrees equality holds whenever k is a prime power. For k ≥ 9 equality holds precisely when there exists an affine plane of order k. For k ≥ 9 every extremizer attaining 2k² is the incidence graph of such a plane with one parallel class deleted.

This improves the upper bound 2k²+k^{3/2}−k−√k+1 in [Cioabă, Koolen, Nozaki and Vermette, Problem 5.1](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2017/02/16SIDMA-1asy27t.pdf#page=14), also discussed in [Cioabă, Gupta, Nozaki and Xiang, §2](https://arxiv.org/pdf/2512.09680#page=3) and [Gupta, §8](https://arxiv.org/pdf/2611.00591#page=15). The bipartite bound and affine examples are known, see [Cioabă, Koolen and Nozaki, Table 1](https://www.numdam.org/item/10.5802/alco.71.pdf#page=9). The step here is forcing bipartiteness at this order. The value at degree four is 35, so the bound cannot hold without a restriction. The exact value when no affine plane exists remains generally open here.

## Local spectral inequalities

Take such a graph of order n=2k²+d with d≥0. Let A be its adjacency matrix, J the all-ones matrix and s=√k. Put
 K=k(k−1),  q=K/n,  r=(k−s)/n,  E=q(k+s),  R=A²−kI.

The following matrices are positive semidefinite by the spectral hypothesis and congruence.
 M=sI−A+rJ,   D=(A+sI)M(A+sI)=EJ−(A+sI)R.
Also M(A+sI)=qJ−R. All entries of R are nonnegative, and its off-diagonal entries are the common-neighbor counts.

The diagonal of D is at most E, and on an edge xy its entry is
 E−(k−1)−c₄(xy)−s R_{xy},
where c₄ counts four-cycles containing the edge. Indeed among the three-step walks from x to y there are 2k−1 with backtracking. Positive semidefiniteness gives
 c₄(xy)+s R_{xy} ≤ 2E−(k−1) ≤ (k−1)/s < s.
This excludes triangles, so the diagonal of D is E. A four-cycle would have entries at most E−k on consecutive vertices and at most E−2s on opposite vertices. Summing all sixteen entries gives at most 16E−8k−8s<0, impossible. Thus R is the zero-one matrix of distance two, with row sum K.

For an edge xy let W be the set of vertices at distance two from both x and y. Write w=|W|. Let O be those at distance two from neither, including x,y themselves, and write o=|O|=2k+d+w. For u=(A+sI)(e_x+e_y) and b the indicator of O, direct substitution gives
 uᵀMu=4E−2(k−1)=U,   bᵀMu=2qo,   bᵀMb≤so+ro²−2.
The subtracted 2 counts xy. By Cauchy–Schwarz U>0 and
 2r(k−1)o²=(4q²−rU)o² ≤ U(so−2).
In particular
 o < sU/(2r(k−1)) = (2ks−d)/(s−1).                 (1)

## Shortest odd cycles

If vertices are at distance at least four, the corresponding D entry is E. Thus their vectors in a Gram representation of D coincide. A shortest odd cycle is isometric, since a shortcut yields a shorter odd closed walk by using one of the two arcs. If it had length at least nine, the two consecutive vertices farthest around it from a given vertex would both have that vertex's Gram vector, impossible for adjacent vertices. The shortest odd cycle must therefore have length five or seven.

First assume k≥9. For each vertex i on the cycle put Sᵢ={i}∪{vertices at distance two from i}. Then |Sᵢ|=K+1 and consecutive intersections have size w. By (1), w+d≤B where B=8 for k=9 and B=2s+3 for k≥10. Indeed 2k/(s−1)=2s+2+2/(s−1), and the bound in (1) is strict.

On a five-cycle, a vertex belonging to t of these sets belongs to at least t−2 consecutive intersections, by the independence number of the cycle. Summing gives
 5(K+1) ≤ 2n+5(B−d),  hence  k²−5k+5+3d ≤ 5B.
For a shortest odd cycle of length seven, consecutive intersections are empty because an intersection gives a five-cycle. Each vertex belongs to at most three sets. Since d≤B,
 7(K+1) ≤ 3n,  hence  k²−7k+7 ≤ 3B.
Both inequalities fail already at k=9 and at k=10, and the left sides grow faster thereafter. Thus the graph is bipartite.

## Degrees five through eight and the seven-cycle obstruction

We first exclude shortest seven-cycles at every k≥5. For a shortest seven-cycle indexed modulo seven, write Hᵢ for the number of length-three paths from i to i+3. Then Hᵢ+Hᵢ₋₃≤k, since the paths from i to its two opposite vertices all use distinct first neighbors. Reuse for one target gives a four-cycle, and reuse between targets gives a triangle or a five-cycle.

Let z=(4,2,−1,−3,−3,−1,2) be supported on the cycle. Put B=(A+(s−2/5)I)M(A+(s−2/5)I). This matrix is positive semidefinite. The cyclic correlations of z at offsets zero, one, two, three are 44,27,−10,−39. On the cycle, R records pairs at offset two, while AR has entry k−1 across an edge, zero across two steps, and Hᵢ from i to i+3. As z sums to zero, applying B to all seven shifts of z gives, with h the average Hᵢ,
 0 ≤ −54(k−1)+20s+78h+(4/25)(44s−54)−16.
For k≥7 the right side is already negative at h=k/2 and decreases thereafter as a function of k with h=k/2.

At k=5 the inequality gives ∑Hᵢ>16. Since 2∑Hᵢ≤35, exactly one of the inequalities Hᵢ+Hᵢ₋₃≤5 has slack one. Label it i=0. Solving successively gives H=(2,3,3,3,2,2,2). Now test z itself, without averaging. The term 78h is replaced by −2∑Hᵢ zᵢzᵢ₊₃=178, making zᵀBz negative.

At k=6 we get ∑Hᵢ>20, so Hᵢ+Hᵢ₋₃=6 for all i, giving Hᵢ=3 on every seven-cycle. We show this is impossible.

Fix a vertex x and let L₃ be its third distance layer. For each y in this layer let Pₓ(y) be the set of first neighbors on shortest paths from x to y. For every edge yz within L₃, any shortest paths from x to y,z form a seven-cycle together with yz, by odd girth. Thus Pₓ(y) and Pₓ(z) are complementary triples. Moreover y cannot have a neighbor u at distance four from x. Indeed u and x have the same Gram vector for D, so R has identical rows there. This last implication follows from D=(A+sI)M(A+sI), since a zero quadratic form on eₓ−eᵤ implies M(A+sI)(eₓ−eᵤ)=0. Then the five neighbors of y other than u are all at distance two from x, impossible with only three paths. Hence every nonisolated vertex in L₃ has exactly three neighbors there.

The nonisolated part of L₃ therefore forms a cubic bipartite graph, and it has at most one component by interlacing, since 3>√6. In particular, for every choice of root all nonisolated third-layer vertices use the same two complementary triples.

Choose x on a seven-cycle, so this component is present. Name its two parts Y,Z and let P be the common triple used by Y. For each a in P and y in Y, let bₐ(y) be the unique middle vertex on the path a,bₐ(y),y. We claim that for each fixed a there are only three possible bₐ(y). Root the distance layers at a. Every z in Z is at distance three from a, via any of its three neighbors y in Y. A shorter path would contradict dist(x,z)=3 or a∉Pₓ(z). Also z has a neighbor c at distance two from x coming via a first neighbor outside P. This c has distance three from a via x, since a shorter path creates a four- or five-cycle or a triangle. Consequently z is nonisolated in the third layer at a. The triple Pₐ(z) avoids x since dist(x,z)=3. Thus all z in Z have the same triple at a, and it consists of bₐ(y) as y ranges over their three neighbors in Y. This proves the claim.

Choose y uniformly in Y. For each a in P the expected number of other vertices with the same bₐ(y) is at least |Y|/3−1 by Cauchy–Schwarz. Those three groups of other vertices are disjoint and avoid the six other vertices reached from y by two component edges, since two common neighbors would create a four-cycle. Thus |Y|−1≥3(|Y|/3−1)+6, a contradiction.

## The remaining five-cycle cases

In degree five and n>50, a five-cycle is immediately impossible. Summing the principal entries of D on it gives at most 25E−10(k−1)−10(s+1), since pairs across two steps have a common neighbor and a three-step path. This is zero at k=5,n=50 and strictly negative above that order. Thus the upper bound holds in degree five.

In degree eight it remains to rule out d≥1 with a five-cycle. The five-set counting argument above gives ∑w≥29−2d. For d≥2, to obtain the integer bound o≤22, return to 2r(k−1)o²≤U(so−2). At n=130 this fails at o=23 and larger, and increasing n only decreases U/r. Hence w≤6−d, contradicting ∑w≥29−2d for d≥2.

At d=1, the same quadratic bound gives o≤23. We exclude o=23, which would have w=6. Let t=2qo/U and f=b−tu, using the vectors in the local inequalities. Then
 fᵀMf ≤ so−2−(4q²/U−r)o² < 1.24.
At a vertex belonging to exactly one of the two distance-two sets, the coordinate of Mf is
 ro−t(2q−1)−|N(v)∩O|.
The first two terms sum to a number strictly between 1.46 and 1.48. These numerical inequalities follow by substitution with 2.82842712<√8<2.82842713. There are 129−23−6=100 such vertices. Thus ‖Mf‖²≥100·0.46², contradicting ‖Mf‖²≤(8+s)fᵀMf as all eigenvalues of M lie in [0,8+s]. Now w≤5 on every edge, contradicting ∑w≥27.

## Degrees six and seven

Assume d>0 and fix an edge xy. We strengthen the local estimate by using that the number of neighbors in a set is integral. Partition the vertices into five cells C,B,L,W,T. Here C={x,y}, B consists of the other neighbors of x and y, L consists of vertices outside C∪B at distance two from exactly one of x and y, W is as before, and T=O∖C. Their sizes are
 2, z=2(k−1), l=2(k−1)²−2w, w, m=2k−2+d+w.
Let p and v count the internal edges of W and T, respectively, and u the edges between L and W. There are h=(k−2)w−2p−u edges between W and T. Indeed each W vertex has exactly two neighbors in B, and every L vertex exactly one. The set B is independent by girth, and all its vertices have one neighbor in C.

Use the vector f with values (a,b,0,−t,t) on the five cells, choosing (a,b,t)=(−27,−9,2) at k=6 and (−16,−5,1) at k=7. Since (kI+A)M is positive semidefinite we have
 0 ≤ ks‖f‖²−(k−s)fᵀAf−‖Af‖²+2kr(∑f)².                (2)
The entries of Af on C equal a+(k−1)b. For the other cells, the following table gives the sum of their entries and a value j such that every entry belongs to j+tℤ.

| Cell | Sum | j |
|---|---|---|
| B | za−2wt | a−t |
| L | lb+t(km−2v−h−u) | b+t |
| W | 2wb+t(h−2p) | 2b+(k−3)t |
| T | t(2v−h) | −t |

For each row of size q′ and sum S, the sum of squares is at least (2j+t)S−q′j(j+t), by summing (x−j)(x−j−t)≥0. Use these lower bounds in (2), with
 fᵀAf=2a²+2zab−4wbt+2(p−h+v)t².

For clarity, the substitution gives an upper bound F(d)−αw−βp−γu−δv for the right side of (2). Here F(d) is obtained by setting w=p=u=v=0 after substitution. The following rounded bounds suffice and follow using 2.44948974<√6<2.44948975 and 2.64575131<√7<2.64575132.

| k | F(1) < | F(2) < | F(3) < | F(4) < | α > | β > | γ > | δ > |
|---|---|---|---|---|---|---|---|---|
| 6 | 510.3 | 317 | 139 | −24 | 170.4 | 205 | 68 | 68 |
| 7 | 210 | 143.1 | 81 | 22 | 42.4 | 54 | 18.7 | 20 |

The four coefficients are independent of d. By (1) we have d<2s, so d≤4 at k=6 and, by parity, d=2 or 4 at k=7.

At k=6, d=4 is impossible, d=3 gives w=0, d=2 gives w≤1, and d=1 gives w≤2. The five-set count 5(K+1)≤2n+∑w excludes a five-cycle at d=2. At k=7, d=4 forces w=0 and d=2 gives w≤3. In the latter case w=3 requires p=u=v=0. The five-set count requires w=3 on every edge of every five-cycle.

It remains to exclude five-cycles at (k,d)=(6,1),(7,2). In both cases any two vertices at distance two have at most one three-step path between them. Indeed every such path and the unique two-step path form a five-cycle. At k=7 consider any cycle written x,a,b,c,y,x. For the edge xy we have b∈W and p=u=0, so b has only its two neighbors a,c in B and all other neighbors in T. This leaves only one three-step path from x to b, since its penultimate vertex must be at distance two from x. Rotating the cycle proves the claim.

At k=6 label the cycle 0,1,2,3,4 and suppose there are at least two three-step paths from 0 to 2. On this cycle take the vectors g=(−1,−2,−1,1,1) and j=(6,6,6,4,4), extended by zero. Then
 gᵀMg+2gᵀ(qJ−R)j+jᵀDj < −0.27,
contradicting positive semidefiniteness of M on g+(A+sI)j. To verify the substitution, the diagonal of D is E, its edge entries are E−5, and its other entries on the cycle are at most E−s−1, with E−s−2 for the pair 0,2.

## The five-cycle Rayleigh test

Fix a five-cycle indexed modulo five. Write Nᵢ for the k−2 neighbors of i outside the cycle. These are disjoint sets, with no edges among them. Indeed an edge would create a triangle, a square, or an additional three-step path across two steps of the cycle. Call the vertices outside the cycle and these sets far vertices.

For every vertex y, let I(y) be the cycle indices at distance two from y. On the cycle these are the two indices at offset ±2. On Nᵢ they are exactly i−1,i+1, since any other index would again give a second three-step path. A far vertex y has exactly one neighbor in Nᵢ for each i∈I(y) and no others in these sets. Its index set cannot contain three consecutive indices. Otherwise, for the middle one there are two three-step paths to y via the other two indices.

Let Fⱼ count far vertices with |I|=j, and split F₂=P+D′ according as the two indices are nonconsecutive or consecutive. Counting indices and consecutive pairs gives
 ∑Fⱼ=n−5(k−1),   ∑jFⱼ=5(k−1)(k−2),   D′+F₃=∑w−5.
In the last equality the sum is over cycle edges. Each three-element index set contains exactly one consecutive pair. Consequently the following bounds hold.

| (k,d) | F₀ | F₁+D′ | P | F₃ |
|---|---|---|---|---|
| (6,1) | 0 | ≤1 | ≥42 | 4 or 5 |
| (7,2) | 0 | 0 | 60 | 10 |

Call the P vertices of the nonconsecutive type the selected vertices. Let m₀ count edges between selected vertices. Counting their edges to far vertices gives m₀≥74 at k=6 and m₀≥130 at k=7. Indeed the selected vertices each have k−2 far neighbors, and the other far vertices have at most 20 or 40 far incidences in total, respectively.

Let Q count edges between selected vertices whose index sets intersect, counting with multiplicity equal to the intersection size. Over all edges the sum of intersection sizes is the sum, over the five indices i, of the numbers of five-cycles through i. This is because an edge between vertices at distance two from i closes a unique five-cycle. Each vertex is on at most k·max(w)/2 such cycles. The five cycle edges already contribute five to the sum, and the edges from three-index vertices to the Nᵢ contribute two per such vertex. Therefore Q≤17 at k=6 and Q≤27 at k=7.

Let ζ=exp(2πi/5), a=2cos(2π/5)=(√5−1)/2. Give each cycle vertex i value Uζⁱ and each vertex in Nᵢ value Vζⁱ. Give each selected vertex with index set {i−1,i+1} value ζⁱ, and all other vertices value zero. Call this vector f. Then |∑f|≤12. Indeed ∑ᵧ∑ⱼ∈I(y) ζʲ=0 by equal distance-two counts. Contributions of cycle vertices and their immediate neighbors sum to zero separately. Each selected vertex contributes a times its value, each three-index set has sum of modulus a by taking complements, and each remaining far vertex contributes at most two in modulus. The table now gives the bound.

For two selected vertices the adjacency contribution along an edge is a when the index sets are disjoint. If the sets meet, it is at least a−√5. Summing all contributions and applying the spectral inequality to real and imaginary parts yields
 0 ≥ f*Af−s‖f‖²−r|∑f|²
   ≥ 5(a−s)U² + 10(k−2)UV − 5s(k−2)V²
      + (2Va−s)P + a m₀ − √5 Q − 144r.
With (U,V)=(11,5) at k=6 the last expression is greater than 24. With (U,V)=(20,8) at k=7 it is greater than 159. These contradictions exclude the remaining five-cycles and finish the proof of bipartiteness whenever n>2k².

## The bipartite case and the extremizers

Each part has size m=n/2. For the biadjacency matrix N, the matrix B=NNᵀ−kI is the restriction of R to one side. It is nonpositive on vectors summing to zero since the nonprincipal singular values of N are at most √k. As B is K-regular and m≥k², J−B is positive semidefinite. This zero-one matrix with unit diagonal represents equal or orthogonal unit vectors. Every class of equal vectors has size a=m−K, and vertices in one class have disjoint neighborhoods. Thus ka≤m, so m≤k² and equality must hold.

In equality there are k classes of k points each. Each neighborhood on the other side is a line meeting every class once. Add the classes themselves as lines. Every two points lie on exactly one line, and each line has k points. For any point off a line the k lines joining it to that line's points are distinct and exactly one of the k+1 lines through it remains. This gives the affine plane axioms.

Conversely delete one parallel class in an affine plane of order k. The incidence graph is connected since points in distinct classes share a line and points in the same class can be joined via another class. It has order 2k² and is k-regular. Here B is the adjacency matrix of the complete multipartite graph with k parts of size k, giving second eigenvalue √k for the incidence graph. Affine planes at every prime power are provided by the usual lines in the two-dimensional vector space over the finite field.
