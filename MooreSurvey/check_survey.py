"""Independent verification of the modular witness table."""
from pathlib import Path
from math import isqrt
import csv, itertools, sys

def require(prop, message):
    if not prop:raise ValueError(message)

def prime(x):
    if x<2:return False
    if x%2==0:return x==2
    return all(x%d for d in range(3,isqrt(x)+1,2))

def divisors(n):
    small = [d for d in range(1,isqrt(n)+1) if n%d==0]
    return small+[n//d for d in reversed(small) if n//d!=d]

def power(x,e,p):
    r=1
    while e:
        if e%2:r=r*x%p
        e//=2
        x=x*x%p
    return r

def symbol(a,p):
    a%=p
    sign=1
    while a:
        while a%2==0:
            a//=2
            if p%8 in (3,5): sign=-sign
        if a%4==3 and p%4==3:sign=-sign
        a,p=p%a,a
    return sign if p==1 else 0

def residue(k,a,rule,p):
    K=k*(k-1)
    m=K+a
    b=m//a
    d=k-a
    if rule=='quotient':return [power(d,b-1,p)*k*k%p]
    if rule=='incidence':
        require(k%p,'degenerate incidence modulus')
        return [power(k,m-b+2,p)*power(d,b-1,p)%p]
    if rule=='quotient-stack':
        require(d%p==0 and (d//p)%p and b%2==1,'invalid reduced rank test')
        sign=1 if b%4==3 else -1
        return [-sign*a%p,-sign*b%p]
    require(k%p==0 and (k//p)%p and (m+b)%2==0,'invalid main rank test')
    sign=1 if (m+b)%4==0 else -1
    if rule=='stack':return [sign*(1-b)%p]
    require(rule=='project' and a%p,'invalid projection')
    return [sign*power(-a,b,p)%p]

def run(src):
    degrees={}
    n=0
    with src.open(encoding='utf8') as f:
        rows=csv.reader(f)
        next(rows)
        for k,group in itertools.groupby(rows,key=lambda row:int(row[0])):
            require(17<=k<=1000000 and k not in degrees,k)
            K=k*(k-1)
            # The factors k and k-1 are coprime, so these are all divisors in range.
            expected={x*y for x in divisors(k) for y in divisors(k-1) if 1<x*y<=k}
            actual=set()
            for _,base,exp,v,a,rule,p,z in group:
                base,exp,v,a,p,z=map(int,[base,exp,v,a,p,z])
                require(1<=exp<=20 and base<=k and prime(base) and base**exp==k-1, (k,'q'))
                require(a in expected and a not in actual and v==2*(K+1),(k,a))
                require(3<=p<=10**6 and prime(p),(k,p))
                require(z in residue(k,a,rule,p) and symbol(z,p)==-1,(k,a,rule,p,z))
                actual.add(a)
                n+=1
            require(expected==actual,(k,'coverage'))
            degrees[k]=2*(K+1)
    require(len(degrees)==18590 and n==319404,'length')
    print('Passed:',len(degrees),'degrees,',n,'candidate larger orders.')
    print('Covered degrees up to 2048:',sum(k<=2048 for k in degrees))
    return degrees
if __name__=='__main__':
    run(Path(__file__).with_name('Survey.csv'))

