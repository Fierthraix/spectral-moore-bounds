"""Check source inventory, reported axioms and theorem inventory, optionally running Lean."""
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
    require({'MooreDensity.own_log_sq', 'MooreDensity.dichotomy_density', 'MooreDensity.DetBox.sorted_maximum', 'MooreDensity.jump_tail', 'MooreDensity.DetBox.frequency', 'MooreDensity.dichotomy_density_gt', 'MooreDensity.gap_density', 'MooreDensity.sorted_top', 'MooreDensity.DetBox.Wide.whole_zero_one_real', 'MooreDensity.exceptional_count', 'MooreDensity.DetBox.Wide.whole_two', 'MooreDensity.DetBox.Wide.whole_classes', 'MooreDensity.clean_density', 'MooreDensity.Restricted.dichotomy', 'MooreDensity.DetBox.Wide.small_tail', 'MooreDensity.large_jump_upper', 'MooreDensity.infinite_exact', 'MooreDensity.DetBox.Full.full_bracket', 'MooreDensity.DetBox.Wide.whole_zero_one_orders', 'MooreDensity.DetBox.all_linear', 'SharpMoore.General.equality_iff', 'MooreDensity.DetBox.atypical_zero', 'MooreDensity.DetBox.Euclid.balanced', 'MooreDensity.maximizers', 'SharpMoore.General.design_iff', 'MooreDensity.upper_gap', 'MooreDensity.candidate_density', 'MooreDensity.faithful_density', 'MooreDensity.DetBox.own_gap', 'MooreDensity.class_faithful', 'MooreDensity.sorted_never', 'MooreDensity.DetBox.short_tiny', 'MooreDensity.DetBox.Full.reciprocal_bracket', 'MooreDensity.cell_prime_square', 'MooreDensity.DetBox.short_decay', 'MooreDensity.three_density', 'MooreDensity.almost_all_window', 'MooreDensity.DetBox.Full.density_345', 'MooreDensity.DetBox.varying_gap', 'MooreDensity.outside_exceptions', 'MooreDensity.uniform_box', 'MooreDensity.almost_all_restricted', 'MooreDensity.DetBox.Wide.whole_zero_one', 'MooreDensity.progression_density', 'MooreDensity.DetBox.one_two', 'MooreDensity.DetBox.Wide.orientation_bound', 'MooreDensity.own_density', 'MooreDensity.square_class_upper', 'MooreDensity.sparse_failure', 'MooreDensity.rho_three_lower', 'MooreDensity.DetBox.typical', 'MooreDensity.lower_density', 'MooreDensity.fixed_reduction', 'MooreDensity.gap_frequency', 'MooreDensity.contribution', 'MooreDensity.jump_law', 'MooreDensity.DetBox.nonplane_overshoot', 'MooreDensity.square_variation', 'MooreDensity.artin_product'} <= set(seen),"essential results")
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
    proc=subprocess.run(['lake','env','lean','Audit.lean'],cwd=root,capture_output=True,encoding='utf8')
    require(proc.returncode == 0, proc.stdout+proc.stderr)
    check(proc.stdout)
