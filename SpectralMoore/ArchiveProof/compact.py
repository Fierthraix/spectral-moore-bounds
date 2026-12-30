"""Translate the original survey and the new certificates to Lean. Standard library only."""
from pathlib import Path
import csv,sys,hashlib
from collections import defaultdict
root=Path(__file__).resolve().parent
src=root/'Survey'
if len(sys.argv)>1:
    out=Path(sys.argv[1])
    out.mkdir(exist_ok=True,parents=True)
else: out=None
def emit(name,s):
    if out: (out/(name+'.lean')).write_bytes(s.encode())
    elif (root/(name+'.lean')).read_bytes()!=s.encode(): raise ValueError(name)

def factors(n):
    fs=[]
    p=2
    while p*p<=n:
        if n%p==0:
            e=0
            while n%p==0:
                n//=p
                e+=1
            fs.append((p,e))
        p+=1
    if n>1:fs.append((n,1))
    return fs

def pack(a,p,i,j,t):
    assert 0<p<10**6 and 0<=i<=9 and 0<=j<=9 and 0<=t<=9
    return a*10**9+p*1000+i*100+j*10+t

cases=defaultdict(dict)
with (src/'Survey.csv').open(encoding='utf8') as stream:
    for w in csv.DictReader(stream):
        k,a,p,res=map(int,(w['k'],w['a'],w['prime'],w['residue']))
        rule=w['rule']
        if rule=='quotient-stack':
            b=k*(k-1)//a+1
            sign=1 if (b+1)//2%2 else -1
            t=4 if sign*a%p==res else 5
        else:t=['quotient','incidence','stack','project'].index(rule)
        assert a not in cases[k]
        cases[k][a]=pack(a,p,0,0,t)
assert len(cases)==18590
with (src/'Witnesses.csv').open(encoding='utf8') as stream:
    for w in csv.DictReader(stream):
        k,a,p,i,j=(int(w[x]) for x in ('k','a','p','i','j'))
        rule=w['rule']
        if rule.startswith('Strong.'):
            rule=rule.replace('Strong.full','Tests.residue').replace('Strong.reduced','Tests.quotient_stack')
        t=['Tests.quotient','Tests.incidence','Tests.residue.1','Tests.residue.2',
           'Tests.quotient_stack.1','Tests.quotient_stack.2','UnitTests.incOdd',
           'UnitTests.incEven','UnitTests.quotOdd','UnitTests.quotEven'].index(rule)
        assert a not in cases[k]
        cases[k][a]=pack(a,p,i,j,t)
ks=sorted(cases)
assert len(ks)==18944 and sum(map(len,cases.values()))==330860
def cert(k):
    fs=factors(k)
    [(q,e)]=factors(k-1)
    ds=[1]
    for p,t in fs+[(q,e)]:ds=[p**i*d for i in range(t+1) for d in ds]
    ds=[a for a in ds if 1<a<=k]
    assert sorted(ds)==sorted(cases[k])
    return f'⟨{k}, {q}, {e}, {fs}, {[cases[k][a] for a in ds]}⟩'

def expr(xs,proof=False):
    if len(xs)==1:return xs[0]
    m=len(xs)//2
    l=expr(xs[:m],proof)
    r=expr(xs[m:],proof)
    if proof:return f'(Segment.join {l} {r} (by decide) (by decide))'
    return f'({l} ++ {r})'
def summary(name,i,j,xs,ys):
    return (f'def list{name} : List ℕ :=\n  '+expr(xs)+'\n\n'+
        f'theorem ok{name} : Segment {ks[i]} {ks[j]} {j-i} list{name} :=\n  '+expr(ys,True)+'\n')
ks.append(1000001)
names=[]
head="""
@[expose] public section
namespace MooreArithmetic.Archive

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

"""
end='\nend MooreArithmetic.Archive\n'
for i in range(0,18944,256):
    name=f'Panel{i//256:02}'
    names.append(name)
    s='module\n\npublic import Compact\n'+head
    xs=[];ys=[]
    for j in range(i,i+256,8):
        data=',\n  '.join(cert(k) for k in ks[j:j+8])
        s+=f'def ks{j} : List ℕ := {ks[j:j+8]}\n\n'
        s+=f'private def cs{j} : List Certificate := [\n  {data}]\n\n'
        s+=f'private theorem good{j} : Segment {ks[j]} {ks[j+8]} 8 ks{j} :=\n  segment cs{j} (by decide +kernel) (by decide +kernel)\n\n'
        xs.append('ks'+str(j));ys.append('good'+str(j))
    s+=summary(name,i,i+256,xs,ys)
    emit(name,s+end)

s='module\n\n'+''.join('public import '+name+'\n' for name in names)+head
s+=summary("Survey",0,18944,['list'+n for n in names],['ok'+n for n in names])
emit("SurveyList",s+end)
print(len(names),"modules. Validated 330860 records for 18944 distinct degrees.")

