"""Generate all additional degree certificates through 10**6. Python 3.10+."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, writer
from hashlib import sha256
from math import isqrt
from pathlib import Path

LIMIT = 1_000_000
LEVEL = ("base", "strong", "unit", "open")
SOURCE_HASH = "6c8e288b2588decb75445a22499b2879a0a42a244aa1c641af79ae2acbebbeee"


def sieve():
    table = list(range(LIMIT+1))
    for p in range(2, isqrt(LIMIT)+1):
        if table[p] == p:
            for x in range(p*p, LIMIT+1, p):
                if table[x] == x:
                    table[x] = p
    return table


def split(n,p):
    e = 0
    while n%p == 0:
        n //= p
        e += 1
    return e,n


def factors(n,table):
    fs = []
    while n > 1:
        p = table[n]
        e,n = split(n,p)
        fs.append((p,e))
    return fs


def candidates(fs,k):
    values = [1]
    for p,e in fs:
        powers = [p**i for i in range(e+1)]
        values = [x*y for x in values for y in powers if x*y <= k]
    return values[1:]


def nonsquare(value,p):
    return pow(value,(p-1)//2,p) == p-1


def choose(k,a,fs,table):
    """Choose the earliest failing level, then one witness within that level."""
    b = 1+k*(k-1)//a
    d = k-a
    if b%2 == 0 and isqrt(d)**2 != d:
        return (0,"Tests.quotient")
    if b*(a-1)%2 and d and isqrt(k)**2 != k:
        return (0,"Tests.incidence")
    best = (3,"open")
    for inc,z,twice in ((True,k,b*(a+1)),(False,d,b+1)):
        if not z or twice%2:
            continue
        h = twice//2
        sign = (-1)**h
        for p,e in (fs if inc else factors(z,table)):
            if p == 2 or e%2 == 0:
                continue
            i,x = e//2,z//(p**e)
            if inc:
                rule = "Tests.residue" if e == 1 else "Strong.full"
                values = [sign*(1-b)]
                if a%p:
                    values.append(sign*pow(-a,b,p))
            else:
                rule = "Tests.quotient_stack" if e == 1 else "Strong.reduced"
                values = [-sign*a,-sign*b]
            for part,res in enumerate(values,1):
                if nonsquare(res,p):
                    w = (int(e>1), f"{rule}.{part}", p, x, 0, i, 0, h, res%p)
                    if not i:
                        return w
                    best = min(best,w)
            if best[0] < 2:
                continue
            f,y = split(a,p)
            c = x*y if f%2 else -y
            res = sign*pow(c,b if inc else 1,p)
            if nonsquare(res,p):
                name = "UnitTests." + ("inc" if inc else "quot") + ("Odd" if f%2 else "Even")
                best = min(best,(2,name,p,x,y,i,f//2,h,res%p))
    return best


def determinant(k,a,rule,primes):
    # Give a modular witness directly to the corresponding Tests field.
    d = k-a
    b = 1+k*(k-1)//a
    for p in primes:
        if k%p == 0:
            continue
        value = pow(d,b-1,p)*k*k
        if rule == "Tests.incidence":
            value *= pow(k,b*(a-1),p)
        if nonsquare(value,p):
            return (0,rule,p,0,0,0,0,0,value%p)
    raise ArithmeticError((k,a,"no determinant witness"))


def generate(out,archive):
    table = sieve()
    primes = [p for p in range(3,LIMIT+1,2) if table[p] == p]
    base = {}
    eligible = 0
    counts,levels,pairs = Counter(),Counter(),Counter()
    out.mkdir(parents=True,exist_ok=True)
    with (out/"Degrees.csv").open("w",encoding="utf8",newline="") as fd, \
         (out/"Witnesses.csv").open("w",encoding="utf8",newline="") as fw:
        dw,ww = writer(fd,lineterminator="\n"),writer(fw,lineterminator="\n")
        dw.writerow("k q_base q_exponent maximum level candidates base strong unit".split())
        ww.writerow("k a b level rule p x y i j h residue".split())
        for k in range(17,LIMIT+1):
            gs = factors(k-1,table)
            if len(gs) != 1:
                continue
            eligible += 1
            fs = factors(k,table)
            cases = {a:choose(k,a,fs,table) for a in candidates(fs+gs,k)}
            counts_here = Counter(w[0] for w in cases.values())
            stage = max(counts_here)
            levels[stage] += 1
            pairs[stage] += len(cases)
            counts.update(counts_here)
            if stage == 0:
                base[k] = len(cases)
            if stage in (0,3):
                continue
            dw.writerow([k,*gs[0],2*(k*(k-1)+1),LEVEL[stage],len(cases),
                         counts_here[0],counts_here[1],counts_here[2]])
            for a,w in sorted(cases.items()):
                if len(w) == 2:
                    w = determinant(k,a,w[1],primes)
                ww.writerow([k,a,1+k*(k-1)//a,LEVEL[w[0]],*w[1:]])
    print("Eligible degrees",eligible,"candidate pairs",sum(counts.values()))
    print("First level | degrees | pairs in those degrees | pairs first excluded at this level")
    for i,name in enumerate(LEVEL):
        print(name,levels[i],pairs[i],counts[i])
    print("Added degrees",levels[1]+levels[2],"complete witness rows",pairs[1]+pairs[2])
    print("Total successful degrees",eligible-levels[3])
    digest = sha256("".join(f"{k},{v}\n" for k,v in base.items()).encode()).hexdigest()
    print("Baseline degree/count SHA256",digest)
    if archive:
        if sha256(archive.read_bytes()).hexdigest() != SOURCE_HASH:
            raise ValueError("Baseline CSV bytes differ from the published snapshot")
        with archive.open(encoding="utf8") as f:
            observed = Counter(int(row["k"]) for row in DictReader(f))
        if base != observed:
            raise ValueError("Baseline degree list differs from published table")
        print("Archived baseline hash, degree set and per-degree counts match.")


if __name__ == "__main__":
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("--out",type=Path,default=Path(__file__).resolve().parent)
    ap.add_argument("--baseline",type=Path,help="Optional path to archived MooreSurvey/Survey.csv")
    args = ap.parse_args()
    generate(args.out,args.baseline)
