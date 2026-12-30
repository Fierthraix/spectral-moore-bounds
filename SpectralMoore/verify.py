"""Check the source bundle, audit logs, table conversion and independent arithmetic."""
import argparse, ast, csv, hashlib, itertools, re, subprocess, sys
from pathlib import Path

root=Path(__file__).resolve().parent
core=root/'StructuralMoore'
ext=root/'ArchiveProof'

def require(p,message):
    if not p: raise ValueError(message)
def read(p):
    return p.read_text(encoding='utf8')
def run(directory,*args):
    subprocess.run([sys.executable,'-B',*args],cwd=directory,check=True)

def audit(directory,source,record):
    wanted=re.findall(r'^#print axioms (\S+)',read(directory/source),re.M)
    seen=[]
    for l in read(directory/record).splitlines():
        m=re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",l)
        if m:
            require(set(m[2].split(', ')) <= {'propext','Classical.choice','Quot.sound'},l)
        else:
            m=re.fullmatch(r"'([^']+)' does not depend on any axioms",l)
            require(m,l)
        seen.append(m[1])
    require(wanted==seen and len(set(seen))==len(seen),record)
    return set(seen)

def rechecked(directory,record,n):
    log=read(directory/record)
    ids=re.findall(r'^Rechecked (\S+) ',log,re.M)
    require(len(ids)==len(set(ids))==n,record)
    ignored=re.findall(r'^Compiler-only entry (\S+)',log,re.M)
    require(all(x.endswith(('._unsafe_rec','._impl')) for x in ignored),ignored)
    require(re.fullmatch(r'Verified '+str(n)+r' modules and \d+ logical declarations\. Skipped '+
               str(len(ignored))+r' compiler entries\.',log.splitlines()[-1]),record)
    print(log.splitlines()[-1],flush=True)
    return set(ids)

def table():
    baseline={}
    for name,src in [('snapshot',ext/'Survey'/'Survey.csv'),('extension',core/'Survey'/'Degrees.csv')]:
        with src.open(encoding='utf8') as f:
            for k,xs in itertools.groupby(csv.DictReader(f),lambda x:int(x['k'])):
                require(k not in baseline, k)
                w=next(xs)
                q,e,v=map(int,(w['q_base'],w['q_exponent'],w['maximum']))
                require(q**e==k-1 and 2*(k*(k-1)+1)==v,(k,v))
                baseline[k]=(q,e,v,name)
    actual=[]
    for i in range(74):
        s=read(ext/f'Panel{i:02}.lean')
        for t in re.findall(r'^def ks\d+ : List ℕ := (\[[^\n]*\])',s,re.M):
            actual+=ast.literal_eval(t)
    require(actual==sorted(baseline) and len(actual)==18944,'Lean degree inventory')
    large=list(map(int,re.findall(r'2\^(\d+)\+1',read(ext/'Combined.lean').split('def covered')[0])))
    require(large==[31,35,43,49,61,67,73,79],'large degrees')
    for e in large:
        k=2**e+1
        baseline[k]=(2,e,2*(k*(k-1)+1),'large')
    require(len(baseline)==18952,'union')
    return 'degree,q_base,q_exponent,maximum_order,group\n'+''.join(
        ','.join(map(str,[k,*baseline[k]]))+'\n' for k in sorted(baseline))

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--full-scan',action='store_true')
    args=parser.parse_args()
    for line in read(root/'SHA256SUMS').splitlines():
        digest,name=line.split('  ',1)
        require(hashlib.sha256((root/name).read_bytes()).hexdigest()==digest,name)
    require(read(root/'Degrees.csv')==table(),'degree table')
    for directory in (core,ext):
        for file in directory.glob('*.lean'):
            require(not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(?:public )?axiom\s',read(file),re.M),file)
    names=audit(core,'Audit.lean','Axioms.txt')
    names.update(audit(ext,'FullAudit.lean','Axioms.txt'))
    names.update(audit(ext,'CombinedAudit.lean','CombinedAxioms.txt'))
    require({'MooreArithmetic.Combined.covered_count','MooreArithmetic.Combined.exact_maxima',
        'MooreArithmetic.Combined.all_maximizers','MooreArithmetic.uniform_excess',
        'MooreArithmetic.Archive.survey_count','MooreArithmetic.Archive.okSurvey'} <= names,'essential goals')
    print(len(names),'distinct axiom checks. All source hashes and the 18,952-degree table match.',flush=True)
    ids=rechecked(core,'Replay.txt',124)
    require({'Overview','ExcessLimit','Maxima','UnitTests'}<=ids,'core')
    extIds=rechecked(ext,'Replay.txt',79)
    require(extIds=={'FastCoverage','FastRows','Compact','SurveyList','AllSurvey'}|
        {f'Panel{i:02}' for i in range(74)},'panels')
    require(rechecked(ext,'CombinedReplay.txt',1)=={'Combined'},'combined')
    run(core,'verify.py')
    run(core/'Survey','batches.py')
    run(core/'Survey','crosscheck35.py')
    run(core/'Survey','test_validator.py')
    run(core/'Survey','verify.py',*([] if args.full_scan else ['--tables-only']))
    run(ext,'compact.py')
    run(ext/'Survey','check_survey.py')
    if args.full_scan:run(core/'Survey','crosscheck_even.py','DegreeScan.py')
    print('Verification of stored evidence passed. See README.md for a fresh kernel replay.')
if __name__=='__main__':main()

