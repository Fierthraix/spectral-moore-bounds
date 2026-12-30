"""Run through lake env from StructuralMoore after the core build.
All new Lean processes use at most two threads. No generated Lean text is trusted.
"""
import os, subprocess, sys, re
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor

base=Path(__file__).resolve().parent
out=base/'build'
out.mkdir(exist_ok=True)
original=[str(Path(p).resolve()) for p in os.environ.get('LEAN_PATH','').split(os.pathsep) if p]
os.environ['LEAN_PATH']=os.pathsep.join([str(out),*original])
os.environ['LEAN_NUM_THREADS']='2'
os.chdir(base)

def run(args, capture=False):
    return subprocess.run(['lean',*args],check=True,encoding='utf8',
                          stdout=subprocess.PIPE if capture else None).stdout

def build(n):
    print('Building',n,flush=True)
    run(['-j2','-DwarningAsError=true','-R','.','-o',str(out/(n+'.olean')),n+'.lean'])

def compare(source,record):
    report=run(['-j2','-DwarningAsError=true',source],True)
    if report.splitlines()!=Path(record).read_text(encoding='utf8').splitlines():
        raise ValueError('Audit output changed in '+source)
    print('Audit reproduced in',source,flush=True)

def replay(source,record):
    report=run(['-j1','-M','6100','--run',source],True)
    if report.splitlines()!=Path(record).read_text(encoding='utf8').splitlines():
        raise ValueError('Replay output changed in '+source)
    print(report.splitlines()[-1],flush=True)

if '--replay-only' not in sys.argv:
    for n in ['FastCoverage','FastRows','Compact']:build(n)
    with ThreadPoolExecutor(max_workers=2 if '--parallel' in sys.argv else 1) as pool:
        list(pool.map(build,[f'Panel{i:02}' for i in range(74)]))
    for n in ['SurveyList','AllSurvey','Combined']:build(n)

compare('FullAudit.lean','Axioms.txt')
compare('CombinedAudit.lean','CombinedAxioms.txt')
replay('Replay.lean','Replay.txt')
replay('JoinReplay.lean','CombinedReplay.txt')

