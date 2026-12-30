"""Check source inventory, reported axioms and projective witness, optionally running Lean."""
from pathlib import Path
import argparse, hashlib, re, subprocess, sys
root = Path(__file__).resolve().parent

def require(ok, what):
    if not ok:
        raise SystemExit('FAIL ' + str(what))

def check(data):
    wanted = re.findall(r'^#print axioms (\S+)',(root/'Audit.lean').read_text(encoding='utf8'),re.M)
    seen = []
    for line in data.splitlines():
        free = re.fullmatch(r"'([^']+)' does not depend on any axioms",line)
        if free:
            seen.append(free.group(1))
            continue
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[([^]]*)\]",line)
        require(m, line)
        require(set(m.group(2).split(', ')) <= {'propext','Classical.choice','Quot.sound'},line)
        seen.append(m.group(1))
    require(seen == wanted and len(set(seen)) == len(wanted), 'axiom coverage')
    require({'SharpMoore.General.verified_endpoints','SharpMoore.General.verified_maxima',
             'SharpMoore.General.equality_iff','SharpMoore.General.design_iff',
             'SharpMoore.General.count_verified','SharpMoore.General.OddExtra.plateau',
             'SharpMoore.General.OddFamily.degree604462909807314587353089',
             'SharpMoore.thirty_ordered','SharpMoore.extremizer_plane_thirty',
             'SharpMoore.eigen_jump','SharpMoore.thirty_exact',
             'MooreArithmetic.all_maximizers','MooreArithmetic.endpoints','MooreArithmetic.maxima',
             'MooreArithmetic.thin_sequence','MooreArithmetic.uniform_excess','MooreArithmetic.exceptional_orders',
             'MooreArithmetic.count_degrees','MooreArithmetic.valid_additional',
             'MooreArithmetic.even_certificate_plateau','MooreArithmetic.cut_plateau',
             'MooreArithmetic.ThirtyTimes.plateau','MooreArithmetic.CubeFamily.plateau'} <= set(seen),'essential results')
    print(len(seen), 'declarations checked, only standard Lean axioms.',flush=True)

parser = argparse.ArgumentParser()
parser.add_argument('--rebuild',action='store_true',help='build the Lean library and regenerate the axiom report in memory')
args = parser.parse_args()
if (root/'SHA256SUMS').exists():
    for row in (root/'SHA256SUMS').read_text(encoding='utf8').splitlines():
        digest, fn = row.split('  ',1)
        require(hashlib.sha256((root/fn).read_bytes()).hexdigest() == digest,fn)
    print('All recorded file hashes match.',flush=True)
for file in root.glob('*.lean'):
    src = file.read_text(encoding='utf8')
    require(not re.search(r'\b(sorry|admit|native_decide|unsafe|implemented_by)\b|^\s*(?:public )?axiom\s',src,re.M),file)
check((root/'Axioms.txt').read_text(encoding='utf8'))
if args.rebuild:
    subprocess.run(['lake','build'],check=True,cwd=root)
    proc=subprocess.run(['lake','env','lean','-j2','Audit.lean'],cwd=root,capture_output=True,encoding='utf8')
    require(proc.returncode == 0, proc.stdout+proc.stderr)
    check(proc.stdout)
subprocess.run([sys.executable,'-B','lowercheck.py'],cwd=root,check=True)

