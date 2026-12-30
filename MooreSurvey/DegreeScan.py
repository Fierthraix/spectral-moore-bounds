"""Degree scan for the finite-field obstructions at the square-root cutoff.

Use ordinary Python 3.10+ with assertions enabled. No third-party packages.
The scan tests necessary conditions only. It does not construct excluded graphs.
"""
from argparse import ArgumentParser
from math import isqrt, prod


def smallest_factors(n):
    sp = list(range(n + 1))
    for p in range(2, isqrt(n) + 1):
        if sp[p] == p:
            for j in range(p*p, n + 1, p):
                if sp[j] == j:
                    sp[j] = p
    return sp


def factors(n, sp):
    while n > 1:
        p, e = sp[n], 0
        while n % p == 0:
            e += 1
            n //= p
        yield p, e


def divisors(fs):
    ds = [1]
    for p, e in fs:
        ds = [x*p**j for x in ds for j in range(e+1)]
    return ds


def bad(x, p):
    # Zero is always a square, even when the form is singular.
    return p > 2 and pow(x, (p-1)//2, p) == p-1


def witness(k, a, ps, sp, extra=False):
    b = 1 + k*(k-1)//a
    d, t = k-a, b*(a-1)
    if not t % 2:
        h = b*(a+1)//2
        sign = 1-2*(h % 2)
        for p in ps:
            if bad(sign*(1-b), p):
                return 'stack', p
            if a % p and bad(sign*pow(-a, b, p), p):
                return 'project', p
    # The unnormalized quotient determinant is d^(b-1) k^2.
    if not b % 2 and isqrt(d)**2 != d:
        return 'quotient', 0
    if extra:
        # Separate extensions requiring a further matrix argument.
        if t % 2 and d and isqrt(k)**2 != k:
            return 'incidence', 0
        if b % 2 and d > 0:
            sign = 1-2*(((b+1)//2) % 2)
            for p, e in factors(d, sp):
                if e == 1 and (bad(-a*sign, p) or bad(-b*sign, p)):
                    return 'quotient-stack', p
    return None


def scan(k, fs, gs, sp, extra=False):
    ps = [p for p,e in fs if p>2 and e==1]
    for a in sorted(x*y for x in divisors(fs) for y in divisors(gs) if 1 < x*y <= k):
        if not witness(k, a, ps, sp, extra):
            return False
    return True


def bit_solve(rows, rhs):
    # Augmented system packed by row, with the final bit as the RHS.
    n = len(rows)
    R = [row | (bit << n) for row,bit in zip(rows, rhs)]
    for i in range(n):
        j = next((j for j in range(i,n) if R[j] >> i & 1), None)
        if j is None:
            return None
        R[i], R[j] = R[j], R[i]
        for j in range(n):
            if j != i and R[j] >> i & 1:
                R[j] ^= R[i]
    return [row >> n for row in R]


def binary_test(k, fs, gs):
    """Complete classifier for scan(..., extra=False) when k-1 is a prime power."""
    assert len(gs)==1
    if k % 4 != 2 or gs[0][1]!=1 or any(e>1 for _,e in fs):
        return False
    ps = [p for p,e in fs if p>2]
    if not any(p % 4 == 3 for p in ps):
        return False
    rows, rhs = [], []
    for i,p in enumerate(ps):
        diag = (bad(2,p) + sum(bad(r,p) for r in ps if r!=p)) % 2
        rows.append((diag<<i) | sum(1<<j for j,r in enumerate(ps) if r!=p and bad(p,r)))
        rhs.append(bad(-1,p))
    v = bit_solve(rows, rhs)
    if v is None:
        return False
    y = prod(p for p,bit in zip(ps,v) if bit)
    x = (k//2)//y
    return isqrt(k-2*x)**2 != k-2*x


def certify(k, fs, gs, sp, extra, primes):
    # Find an explicit modular certificate for every non-square determinant.
    ps = [p for p,e in fs if p>2 and e==1]
    result = []
    for a in sorted(x*y for x in divisors(fs) for y in divisors(gs) if 1 < x*y <= k):
        b = 1 + k*(k-1)//a
        d = k-a
        rule, p = witness(k, a, ps, sp, extra)
        if rule in ('incidence', 'quotient'):
            p = next(r for r in primes if k*d % r and bad(d if rule=='quotient' else k, r))
            value = pow(d,b-1,p)*k*k
            if rule == 'incidence':
                value *= pow(k,b*(a-1),p)
        elif rule == 'quotient-stack':
            sign = (-1)**((b+1)//2)
            value = -a*sign if bad(-a*sign,p) else -b*sign
        else:
            sign = (-1)**(b*(a+1)//2)
            value = sign*((1-b) if rule=='stack' else pow(-a,b,p))
        assert bad(value,p)
        result.append((a,rule,p,value%p))
    return result


def run(limit, detail):
    sp = smallest_factors(max(limit, 5000))
    primes = [p for p in range(3,len(sp)) if sp[p]==p]
    core, wider, binary, multi = [], [], [], []
    candidates = nextra = maxprime = 0
    for k in range(17,limit+1):
        gs = list(factors(k-1,sp))
        if len(gs)!=1:
            continue
        candidates += 1
        fs = list(factors(k,sp))
        ok = scan(k,fs,gs,sp)
        quick = binary_test(k,fs,gs)
        assert ok == quick, (k,ok,quick)
        if quick:
            binary.append(k)
            if len(fs)>=4:
                multi.append(k)
        if ok:
            core.append(k)
        elif scan(k,fs,gs,sp,True):
            wider.append(k)
        else:
            continue
        cert = certify(k,fs,gs,sp,not ok,primes)
        maxprime = max(maxprime,max(row[2] for row in cert))
        nextra += len(cert)
        if k in detail:
            print('k =',k,'order =',2*(k*(k-1)+1),'prime powers =',fs)
            print('a, rule, modulus, nonsquare residue')
            for row in cert:
                print(*row)
    print('Limit and degrees checked',limit,candidates)
    print('Core count and first 40',len(core),core[:40])
    print('Extra count and first 40',len(wider),wider[:40])
    print('Binary classifier agreed in all cases, successes with at least 3 odd factors',len(multi))
    print('First three-odd-factor degrees',multi[:20])
    print('Explicit witnesses, largest prime',nextra,maxprime)
    return core,wider,binary,multi


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('limit',type=int,nargs='?',default=100000)
    parser.add_argument('--detail',type=int,nargs='*',default=[])
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    run(args.limit,args.detail)

