"""Use the pinned Lean and a preconfigured external LEAN_PATH. No fetch."""
import os, sys, subprocess
from recheck_kernel import order, root, replay

os.chdir(root)
out=root/'.lake'/'build'/'lib'/'lean'
out.mkdir(parents=True,exist_ok=True)
os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ['LEAN_PATH']
os.environ['LEAN_NUM_THREADS']='2'
subprocess.run([sys.executable,'-B','verify.py'],check=True)
for name in order:
    print('Building',name,flush=True)
    subprocess.run(['lean','-j1','-DwarningAsError=true','-R','.','-o',str(out/(name+'.olean')),name+'.lean'],check=True)
audit=subprocess.run(['lean','-j2','-DwarningAsError=true','Audit.lean'],capture_output=True,text=True,
                     encoding='utf8',check=True)
if audit.stdout.splitlines()!=(root/'Axioms.txt').read_text(encoding='utf8').splitlines():
    raise RuntimeError('Axiom report differs from the supplied record')
replay(offline=True)

