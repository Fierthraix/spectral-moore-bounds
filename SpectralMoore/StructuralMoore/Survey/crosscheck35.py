"""Independent integer check of the signed certificate and all proper divisors at r=35."""
from math import isqrt, prod

P = (3, 11, 43, 281, 86171)
K = 2**35 + 1
C = 40758883
A = 843
L = 6793147
B = (
    (1, 0, 0, 1, 0),
    (0, 0, 0, 0, 0),
    (1, 1, 0, 0, 0),
    (1, 1, 1, 1, 0),
    (0, 1, 1, 1, 0),
)


def is_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def nonsquare(n, p):
    return int(pow(n % p, (p - 1) // 2, p) == p - 1)


def check():
    assert __debug__, "Run with Python assertions enabled"
    assert prod(P) == K and len(P) == len(set(P))
    assert all(is_prime(p) for p in (*P, L))
    adj = [[nonsquare(q, p) for q in P] for p in P]
    lap = [row[:] for row in adj]
    for i, p in enumerate(P):
        lap[i][i] = (sum(adj[i]) + nonsquare(-1, p)) % 2
    assert K == C * A and C % 4 == 3
    for i, row in enumerate(B):
        for j, col in enumerate(zip(*lap)):
            b = sum(a*b for a, b in zip(row, col)) % 2
            assert b == (int(i == j) ^ int(j == 1 and C % P[i] == 0))
    kernel, survivors = [], []
    for mask in range(1 << len(P)):
        x = tuple((mask >> i) & 1 for i in range(len(P)))
        divisor = prod(p for p, bit in zip(P, x) if bit)
        if all(sum(b*v for b, v in zip(row, x)) % 2 == 0 for row in lap):
            kernel.append(divisor)
        if divisor in (1, K):
            continue
        b = K * (K - 1) // divisor + 1
        h, r = divmod(K * (K - 1) + divisor + b, 2)
        assert r == 0 and b % 4 == 1
        sign = -1 if h % 2 else 1
        if all(not nonsquare(sign * (1 - b), p) and
               (divisor % p == 0 or not nonsquare(sign * pow(-divisor, b, p), p))
               for p in P):
            survivors.append(divisor)
    assert kernel == [1, C]
    assert survivors == [A]
    assert K - A == L * 5058 and 5058 % L != 0
    assert nonsquare(A, L)
    print(f"k = {K}, prime factors = {P}")
    print(f"Kernel supports as divisors = {kernel}")
    print(f"Proper nontrivial divisors passing both full tests = {survivors}")
    print(f"Quotient obstruction verified at {L}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions must be enabled")
    check()
