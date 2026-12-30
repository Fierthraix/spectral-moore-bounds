"""Generate a stand-alone table of modular witnesses for the Lean necessary conditions."""
from DegreeScan import smallest_factors, factors, scan, certify
from pathlib import Path
import sys

def run(out,limit=10**6):
    sp=smallest_factors(limit)
    primes=[p for p in range(3,limit+1) if sp[p]==p]
    ncases=ndegrees=eligible=0
    with (out/'Survey.csv').open('w',encoding='utf8',newline='') as f:
        f.write('k,q_base,q_exponent,maximum,a,rule,prime,residue\n')
        for k in range(17,limit+1):
            gs=list(factors(k-1,sp))
            if len(gs)!=1:continue
            eligible+=1
            fs=list(factors(k,sp))
            if not scan(k,fs,gs,sp,True):continue
            ndegrees+=1
            q,e=gs[0]
            for a,rule,p,r in certify(k,fs,gs,sp,True,primes):
                f.write(f'{k},{q},{e},{2*(k*(k-1)+1)},{a},{rule},{p},{r}\n')
                ncases+=1
    print(eligible,'eligible;',ndegrees,'successful;',ncases,'rows.')
if __name__=='__main__':
    if not __debug__:sys.exit('Enable Python assertions')
    run(Path(__file__).resolve().parent)

