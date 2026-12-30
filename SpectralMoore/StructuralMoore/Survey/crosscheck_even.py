"""External arithmetic cross-check for EvenCertificate. No Lean declarations are generated."""
from math import isqrt, prod
from pathlib import Path
import runpy
import sys


def nonsquare(x, p):
    return int(pow(x % p, (p - 1)//2, p) == p-1)


def act(A, x):
    return sum(((row & x).bit_count() % 2) << i for i, row in enumerate(A))


def certificate(m, primes):
    n = len(primes)
    if not any(p % 4 == 3 for p in primes):
        return False
    A = []
    for i, p in enumerate(primes):
        edges = sum(nonsquare(q, p) << j for j, q in enumerate(primes))
        A.append(edges ^ (((edges.bit_count() + nonsquare(-2, p)) % 2) << i))
    target = sum(nonsquare(-1, p) << i for i, p in enumerate(primes))
    # Elementary row operations with explicit transformation rows.
    rows = [(a, 1 << i) for i, a in enumerate(A)]
    pivots = []
    for i in range(n):
        r = len(pivots)
        pivot = next((j for j in range(r, n) if (rows[j][0] >> i) & 1), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        a, b = rows[r]
        for j, (x, y) in enumerate(rows):
            if j != r and (x >> i) & 1:
                rows[j] = (x ^ a, y ^ b)
        pivots.append(i)
    if len(pivots) < n-1:
        return False
    B = [0]*n
    w = ((1 << n)-1) ^ sum(1 << i for i in pivots)
    v = w
    for i, (a, b) in zip(pivots, rows):
        B[i] = b
        if a & w:
            v |= 1 << i
    for i in range(n):
        x = 1 << i
        assert act(B, act(A, x)) == (x ^ (v if w & x else 0))
    def value(z):
        return prod(p for j, p in enumerate(primes) if (z >> j) & 1)
    if v and act(A, v) == 0:
        u = value(v)
        d = 2*m - 2*(m//u)
        if u % 4 == 1 or isqrt(d)**2 == d:
            return False
    z = act(B, target)
    for candidate in (z, z ^ v):
        if act(A, candidate) == target and value(candidate) % 4 == 3:
            return False
    return True


def main(source, limit):
    oracle = runpy.run_path(str(source))
    sp = oracle['smallest_factors'](limit)
    tested = success = 0
    for k in range(17, limit+1):
        q = list(oracle['factors'](k-1, sp))
        if len(q) != 1:
            continue
        f = list(oracle['factors'](k, sp))
        brute = oracle['scan'](k, f, q, sp)
        ok = k % 4 == 2 and q[0][1] == 1 and all(e == 1 for _, e in f)
        if ok:
            ok = certificate(k//2, [p for p, _ in f if p != 2])
        assert ok == brute, (k, f, q, brute, ok)
        tested += 1
        success += int(ok)
    print(f"Bound {limit}, eligible degrees {tested}, certificates {success}, differences 0")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    main(Path(sys.argv[1]), int(sys.argv[2]) if len(sys.argv)>2 else 10**6)
