"""Send each local module's private payload to the kernel again. Run after lake build."""
from pathlib import Path
import re, subprocess, json
root=Path(__file__).resolve().parent
mods=json.loads((root/'lakefile.toml').read_text(encoding='utf8').split('roots = ')[1])
order=[]
base=set()

def visit(n):
    if n.startswith('Mathlib.'):
        base.add(n)
        return
    if n in order:return
    if n not in mods or not n.isalnum():raise ValueError(n)
    data=(root/(n+'.lean')).read_text(encoding='utf8')
    for m in re.findall(r'^(?:public )?import (?:all )?([\w.]+)',data,re.M):
        visit(m)
    order.append(n)

for n in mods:visit(n)
def replay(offline=False):
    command=[] if offline else ['lake','env']
    subprocess.run(command+['lean','-j1','-M','9300','--run','Recheck.lean',*sorted(base),'--local',*order],
                   cwd=root,check=True)
if __name__=='__main__':replay()

