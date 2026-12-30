"""Independent exact check of the degree-30 example in ProjectivePlane.lean.

Run with Python 3.10 or later. No imported proof data or numerical eigensolver.
The upper bound is outside this check.
"""
from collections import Counter, deque
from itertools import product
from math import isqrt

Q = 29
M = Q * Q + Q + 1


def ray(v):
    """Normalize a nonzero vector so that its first nonzero entry is one."""
    a = next(t for t in v if t % Q)
    return tuple(t * pow(a, -1, Q) % Q for t in v)


def lean_hit(i, j):
    """Indices 0..840 are finite, 841..869 are parallel labels, 870 is the pole."""
    n = Q * Q
    if i < n and j < n:
        x, y = divmod(i, Q)
        a, b = divmod(j, Q)
        return (y + b - x * a) % Q == 0
    if i < n or j < n:
        return min(i, j) // Q == max(i, j) - n
    return i == M - 1 or j == M - 1


def check():
    assert all(Q % p for p in range(2, isqrt(Q) + 1))
    all_rays = {ray(v) for v in product(range(Q), repeat=3) if any(v)}
    points = ([ray((x, y, 1)) for x, y in product(range(Q), repeat=2)]
              + [ray((1, a, 0)) for a in range(Q)] + [ray((0, 1, 0))])
    lines = ([ray((a, -1, -b)) for a, b in product(range(Q), repeat=2)]
             + [ray((1, 0, -x)) for x in range(Q)] + [ray((0, 0, 1))])
    assert len(points) == len(lines) == len(all_rays) == M == 871
    assert set(points) == all_rays == set(lines)

    adj = [set() for _ in range(2 * M)]
    for i, (x, y, z) in enumerate(points):
        for j, (a, b, c) in enumerate(lines):
            incident = (x*a + y*b + z*c) % Q == 0
            assert incident == lean_hit(i, j)
            if incident:
                adj[i].add(M + j)
                adj[M + j].add(i)
    assert all(len(row) == 30 for row in adj)
    assert all(i not in row and all(i in adj[j] for j in row)
               for i, row in enumerate(adj))
    assert sum(map(len, adj)) // 2 == 26130

    dist = {0: 0}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in adj[i]:
            if j not in dist:
                dist[j] = dist[i] + 1
                queue.append(j)
    assert len(dist) == len(adj) == 1742
    assert Counter(dist.values()) == {0: 1, 1: 30, 2: 870, 3: 841}

    # The two blocks of adjacency squared via integer bit intersections.
    rows = [sum(1 << j for j in row) for row in adj]
    for offset in (0, M):
        side = rows[offset:offset + M]
        for i, a in enumerate(side):
            for j, b in enumerate(side):
                assert (a & b).bit_count() == 1 + Q * (i == j)
    assert Q + M == 30**2
    print(f"Compared {M*M} homogeneous incidences with the affine cases.")
    print(f"Connected simple graph, {2*M} vertices, 26130 edges, degree 30.")
    print(f"Verified {2*M*M} entries of the two Gram matrices, both 29 I + J.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without optimization so assertions are active.")
    check()
