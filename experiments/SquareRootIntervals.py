'''Elementary arithmetic filter for orders at the square-root threshold.'''
from math import isqrt

def factors(n):
    p = 2
    while p*p <= n:
        e = 0
        while n % p == 0:
            e += 1
            n //= p
        if e:
            yield p,e
        p += 1
    if n > 1:
        yield n,1

def obstruct(z,a,b):
    if z == 0 or a == 1:
        return False
    h = b*(a-1)
    if h % 2:
        return isqrt(z)**2 != z
    for p,e in factors(z):
        if p == 2 or e % 2 == 0:
            continue
        a0,nu = a,0
        while a0 % p == 0:
            a0 //= p
            nu += 1
        D = a0 if nu % 2 == 0 else -a0*(z//p**e)
        if b % 2 == 0:
            D = 1
        D *= (-1)**(h//2)
        if all((x*x-D) % p for x in range(p)):
            return True
    return False

def possible(k):
    K = k*(k-1)
    for a in range(2,k+1):
        if K % a:
            continue
        b = K//a + 1
        if a == k and obstruct(k,k*k+k+1,1):
            continue
        if obstruct(k,a,b) or obstruct(k-a,b,1):
            continue
        yield a

def solved(bound):
    return [k for k in range(17,bound+1)
            if len(list(factors(k-1))) == 1 and not list(possible(k))]

def paired_primes(bound):
    """Sufficient criterion in the final section of SquareRootIntervals.md."""
    for p in range(11,bound,8):
        if (list(factors(p)) == [(p,1)]
            and list(factors(2*p-1)) == [(2*p-1,1)]
            and isqrt(2*p-2)**2 != 2*p-2):
            yield p


if __name__ == '__main__':
    print(solved(1024))
    ps = list(paired_primes(50000))
    if len(ps) != 173 or ps[0] != 139 or any(list(possible(2*p)) for p in ps):
        raise ArithmeticError("Unexpected result for paired primes")
    print("Paired primes verified through p < 50000", len(ps))
