"""Independent verifier for Degrees.csv and Witnesses.csv. No generator imports."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from csv import reader
from functools import lru_cache
from hashlib import sha256
from math import isqrt
from pathlib import Path

BASELINE = "adc780e7b88487228e71485ca164f3a9b6598e9f9b7aa038cd9a41c61707b707"
NAMES = ("base","strong","unit","open")
BOUND = 1_000_000


def require(ok, where):
    if not ok:
        raise ValueError(where)


def csv_rows(path, expected_header):
    with path.open(encoding="utf8",newline="") as f:
        data = reader(f)
        require(next(data) == expected_header.split(), (path,"header"))
        yield from data


def primes(n):
    # Eratosthenes. The generator instead enumerates k and factors k-1.
    ok = bytearray([1])*(n+1)
    for p in range(2,n+1):
        if ok[p]:
            yield p
            if p*p <= n:
                ok[p*p::p] = bytes((n-p*p)//p+1)


SMALL = tuple(primes(isqrt(BOUND)))


def eligible():
    for p in primes(BOUND-1):
        t = p
        while t < BOUND:
            if t >= 16:
                yield t+1
            t *= p


@lru_cache(maxsize=8192)
def factor(n):
    require(1 <= n <= BOUND, ("factor",n))
    result = []
    for p in SMALL:
        if p*p > n:
            break
        if not n%p:
            e = 0
            while not n%p:
                n //= p
                e += 1
            result.append((p,e))
    if n != 1:
        result.append((n,1))
    return tuple(result)


def prime(p):
    return 2 <= p <= BOUND and factor(p) == ((p,1),)


def divisors(n):
    small = [a for a in range(1,isqrt(n)+1) if n%a == 0]
    return small + [n//a for a in reversed(small) if a*a != n]


def candidates(k):
    # Coprimality gives unique products, including the boundary a=k.
    return {x*y for x in divisors(k) for y in divisors(k-1) if 1 < x*y <= k}


def jacobi(a,p):
    a %= p
    s = 1
    while a:
        if a%2 == 0:
            if p%8 in (3,5):
                s = -s
            a //= 2
        else:
            if a%4 == p%4 == 3:
                s = -s
            a,p = p%a,a
    return s if p == 1 else 0


def power(x,e,p):
    # Left-to-right binary exponentiation for exact witness values.
    t = 1
    for bit in bin(e)[2:]:
        t = t*t%p
        if bit == '1':
            t = t*x%p
    return t


def check_witness(k,a,b,stage,rule,p,x,y,i,j,h,residue):
    key = (k,a,rule)
    n = k*(k-1)+a
    d = k-a
    require(1 < a <= k and b*a == n, (key,"class size"))
    require(prime(p) and p > 2 and 0 < residue < p, (key,"modulus"))
    require(0 <= i <= 10 and 0 <= j <= 10 and 0 <= x <= BOUND and 0 <= y <= BOUND,
            (key,"parameter range"))
    require(stage in NAMES[:3], (key,"level"))
    family,field,*part = rule.split(".")
    require(family == {"base":"Tests","strong":"Strong","unit":"UnitTests"}[stage],
            (key,"field family"))
    if field in ("incidence","quotient"):
        require(family == "Tests" and not part and x == y == i == j == h == 0, key)
        value = power(d,b-1,p)*k*k
        if field == "incidence":
            require(k%p != 0, (key,"incidence modulus"))
            value *= power(k,n-b,p)
    else:
        is_inc = field in ("residue","full","incEven","incOdd")
        z = k if is_inc else d
        require(z > 0 and z == p**(2*i+1)*x and x%p != 0, (key,"multiplier"))
        require((n+b if is_inc else b+1) == 2*h, (key,"dimension"))
        sign = -1 if h%2 else 1
        if family == "UnitTests":
            require(not part and field in ("incEven","incOdd","quotEven","quotOdd"),key)
            # Match the four UnitTests fields literally. Removing all p-powers
            # from a enforces the canonical y, stronger than necessary in Lean.
            if field == "incOdd":
                require(a == p**(2*j+1)*y, (key,"odd class exponent"))
                value = sign*power(x*y,b,p)
            elif field == "incEven":
                require(a == p**(2*j)*y, (key,"even class exponent"))
                value = sign*power(-y,b,p)
            elif field == "quotOdd":
                require(a < k and a == p**(2*j+1)*y, (key,"odd class exponent"))
                value = sign*x*y
            else:
                require(a == p**(2*j)*y, (key,"even class exponent"))
                value = -sign*y
            require(y%p != 0, (key,"class unit"))
        else:
            require(y == j == 0 and part in (["1"],["2"]),key)
            if family == "Tests":
                require(i == 0 and field in ("residue","quotient_stack"),key)
            else:
                require(i > 0 and field in ("full","reduced"),key)
            if is_inc and part == ["1"]:
                value = sign*(1-b)
            elif is_inc:
                require(a%p != 0,(key,"projection"))
                value = sign*power(-a,b,p)
            else:
                value = -sign*(a if part == ["1"] else b)
    require(residue == value%p and jacobi(residue,p) == -1,(key,"nonsquare residue"))


def first_failure(k,a):
    # Work directly with square classes instead of materializing powers.
    n = k*(k-1)+a
    b,d = n//a,k-a
    if (b-1)%2 and isqrt(d)**2 != d:
        return 0
    if d and (n-b)%2 and isqrt(k)**2 != k:
        return 0
    best = 3
    for z,dim,inc in ((k,n+b,True),(d,b+1,False)):
        if not z or dim%2:
            continue
        sign = 1 if dim%4 == 0 else -1
        for p,e in factor(z):
            if p == 2 or not e%2:
                continue
            if inc:
                v = sign*(1-b)
                w = sign*(-a if b%2 else 1) if a%p else 0
            else:
                v,w = -sign*a,-sign*b
            if jacobi(v,p) < 0 or jacobi(w,p) < 0:
                if e == 1:
                    return 0
                best = 1
            if best < 2:
                continue
            y,odd = a,False
            while y%p == 0:
                odd = not odd
                y //= p
            c = y*(z//p**e if odd else -1)
            if jacobi(sign*(1 if inc and b%2 == 0 else c),p) < 0:
                best = 2
    return best


def check_tables(directory):
    degrees = {}
    for row in csv_rows(directory/"Degrees.csv",
                        "k q_base q_exponent maximum level candidates base strong unit"):
        k,t,e,N,stage,n,base,strong,unit = row
        k,t,e,N,n,base,strong,unit = map(int,(k,t,e,N,n,base,strong,unit))
        require(17 <= k <= BOUND and k not in degrees and prime(t) and 1 <= e <= 20
                and k-1 == t**e and N == 2*(k*(k-1)+1), (k,"degree"))
        require(n == base+strong+unit and min(base,strong,unit) >= 0 and strong+unit > 0,
                (k,"row counts"))
        require(stage == ("unit" if unit else "strong"),(k,"level"))
        degrees[k] = (base,strong,unit)
    cases = defaultdict(dict)
    rules = Counter()
    for row in csv_rows(directory/"Witnesses.csv","k a b level rule p x y i j h residue"):
        k,a,b,stage,rule,*data = row
        k,a,b = map(int,(k,a,b))
        require(k in degrees and a not in cases[k],(k,a,"unexpected or duplicate"))
        check_witness(k,a,b,stage,rule,*map(int,data))
        actual = first_failure(k,a)
        require(NAMES[actual] == stage,(k,a,"earlier rule",actual))
        cases[k][a] = actual
        rules[rule] += 1
    for k,counts in degrees.items():
        require(set(cases[k]) == candidates(k), (k,"incomplete coverage"))
        observed = Counter(cases[k].values())
        require(tuple(observed[i] for i in range(3)) == counts,(k,"counts"))
    require(len(degrees) == 354 and sum(rules.values()) == 11456,"table size")
    print("Verified",len(degrees),"complete degrees and",sum(rules.values()),"exclusions.")
    for rule,n in sorted(rules.items()):
        print(rule,n)
    return degrees


def full_scan(degrees):
    base = {}
    added = {}
    levels,pairs,counts = Counter(),Counter(),Counter()
    for k in eligible():
        kinds = Counter(first_failure(k,a) for a in candidates(k))
        level = max(kinds)
        levels[level] += 1
        pairs[level] += sum(kinds.values())
        counts.update(kinds)
        if level == 0:
            base[k] = kinds[0]
        elif level != 3:
            added[k] = tuple(kinds[i] for i in range(3))
    require(degrees == added,"additional degrees or per-degree levels differ")
    digest = sha256("".join(f"{k},{base[k]}\n" for k in sorted(base)).encode()).hexdigest()
    require(digest == BASELINE,"baseline degree/count fingerprint")
    require(sum(levels.values()) == 78725 and sum(counts.values()) == 1938409,"population")
    print("Independent full scan matches every additional degree and the archived baseline fingerprint.")
    print("First level | degrees | pairs in those degrees | pairs first excluded at this level")
    for i,name in enumerate(NAMES):
        print(name,levels[i],pairs[i],counts[i])
    print("Total successful degrees",sum(levels[i] for i in range(3)))


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--tables-only",action="store_true",help="Skip the full population rescan")
    ap.add_argument("--dir",type=Path,default=Path(__file__).resolve().parent)
    args = ap.parse_args()
    result = check_tables(args.dir)
    if not args.tables_only:
        full_scan(result)
