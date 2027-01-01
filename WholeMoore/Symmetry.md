# Symmetry of the possible intermediate orders

Put $k=q+1$ and let $q$ range over primes. For a proportion tending to 1 of these primes the following holds simultaneously for all integers $1<a<k-1$ and all connected simple $k$-regular graphs of order $2(k(k-1)+a)$ with second largest adjacency eigenvalue at most $\sqrt k$.

* An automorphism $g$ satisfying $g(i)\in\mathrm{twins}(i)$ for every vertex $i$ is the identity. The definition of twins here is [SharpTwins.lean](SharpTwins.lean). Two different points in the same class have no common line, and the dual description holds for lines.
* Suppose each class is partitioned into cells of a common size $r$ and $a=cr$. The compatibility condition is $|C_i\cap N(j)|=|C_j\cap N(i)|$ for every pair of vertices, where $C_i$ is the cell of $i$ and $N(j)$ the neighborhood of $j$. Then both $c$ and $r$ are squares. In particular, when $a$ is the square of a prime the only choices are $r=1,a$.

The Lean statements are [CompatibleCells](CellDefs.lean), [cell_squares, cell_prime_square and faithful_density](CellRigidity.lean). The first two use the simultaneous arithmetic hypotheses Restricted and cleanSquares, proved to hold outside prime-relative density zero.

## Proof outline

The earlier restrictions give that $a$ is an odd square dividing $k$ for almost all prime predecessors. The number $b=1+k(k-1)/a$ of classes on each side is then odd. Every nonempty incidence block between two classes is a matching. The balance condition ensures that the induced map on cells respects these matchings.

Compress the incidence matrix on both sides to the cells and normalize by their common size. The Gram matrix argument in [CellMatrix.lean](CellMatrix.lean), [CellResidue.lean](CellResidue.lean) and [CellGraph.lean](CellGraph.lean) shows that for every odd prime $p$ dividing $k$ exactly once with $p\nmid a$,

$$(-1)^{(c-1)/2}c\text{ is a square modulo }p.$$

For fixed nonsquare $c$ this constraint excludes almost all prime predecessors by [PartitionAP.lean](PartitionAP.lean) and [PartitionRatio.lean](PartitionRatio.lean). The square-divisor tail controls the possibility of an unbounded class size in [CleanSquares.lean](CleanSquares.lean). With $a$ and $c$ squares, $r$ is a square too.

Finally, an automorphism preserving every class is determined by the image of any one vertex. An image determines those of the neighbors via the matchings, and connectedness propagates this information. A nontrivial such group would contain a subgroup of prime order. Its orbits give compatible cells of that prime size by [OrbitCells.lean](OrbitCells.lean), a contradiction.

The conclusion permits automorphisms that permute the classes. It is conditional on a graph of the indicated order existing.
