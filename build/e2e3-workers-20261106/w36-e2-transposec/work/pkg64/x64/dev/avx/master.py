"""master.py [--jobs N] [--only regex]: assign a tactic key to every VC of the AVX unit and compile each VC (one file per VC); writes master_u1.json (vc -> [key, ok, message])"""
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

d = Path(__file__).resolve().parent
sys.path.insert(0, str(d))
import avx_tacs

PRE = 'xnn_x64_transposec_ukernel__4x4_reuse_multi_avx_'
goal = (d / 'gen_u1/u1_exp_goal.v').read_text()
names = re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)


def key_of(n):
    s = n.replace(PRE, '')
    m = re.fullmatch(r'partial_solve_wit_(\d+)', s)
    if m:
        k = int(m.group(1))
        if 8 <= k <= 11:
            return 'mll_%d' % (k - 8)
        if 26 <= k <= 28:
            return 'mlt_%d' % (k - 26)
        return 'aux'
    m = re.fullmatch(r'partial_solve_wit_(\d+)_pure', s)
    if m:
        k = int(m.group(1))
        if 8 <= k <= 11:
            return 'mlp_l%d' % (k - 8)
        if 26 <= k <= 28:
            return 'mlp_t%d' % (k - 26)
        return 'g0'
    m = re.fullmatch(r'entail_wit_(\d+)', s)
    if m:
        k = int(m.group(1))
        return {1: 'ent1c', 2: 'e2', 4: 'e4', 5: 'e5', 14: 'e14', 17: 'e17', 36: 'e36'}.get(k, 'e6e' if k == 6 else 'e7' if 7 <= k <= 13 else 'e18' if 18 <= k <= 34 else 'g0')
    m = re.fullmatch(r'entail_wit_(\d+)_(\d+)', s)
    if m:
        k = int(m.group(1))
        return {3: 'e3', 15: 'e15v', 16: 'e16v', 26: 'e26d', 35: 'e35'}.get(k, 'g0') if not (k == 35 and m.group(2) == '3') else 'e35c'
    if s == 'min_return_wit_1':
        return 'minr1'
    if s in ('min_return_wit_2', 'doz_return_wit_1', 'doz_return_wit_2'):
        return 'ret'
    if s == 'round_down_po2_return_wit_1':
        return 'rdr1'
    if s == 'return_wit_1':
        return 'retk2'
    return 'g0'


def main():
    jobs = int(sys.argv[sys.argv.index('--jobs') + 1]) if '--jobs' in sys.argv else 12
    only = re.compile(sys.argv[sys.argv.index('--only') + 1]) if '--only' in sys.argv else None
    sel = [n for n in names if not only or only.search(n)]


    def one(n):
        k = key_of(n)
        tac = avx_tacs.TACS.get(k, k)
        r = subprocess.run(['python3', str(d / 'probe_one.py'), 'u1', n, tac], capture_output=True, text=True)
        return n, k, r.returncode == 0, (r.stdout + r.stderr).strip()[-250:]


    with ThreadPoolExecutor(jobs) as ex:
        res = list(ex.map(one, sel))
    out = d / 'master_u1.json'
    old = json.loads(out.read_text()) if out.exists() else {}
    for n, k, ok, m in res:
        old[n.replace(PRE, '')] = [k, ok, m]
    out.write_text(json.dumps(old, indent=1, sort_keys=True))
    bad = [(n, k, m) for n, k, ok, m in res if not ok]
    print('ok %d / %d' % (len(res) - len(bad), len(res)))
    for n, k, m in bad:
        print('FAIL', n.replace(PRE, ''), k, m.replace('\n', ' | ')[:200])


if __name__ == '__main__':
    main()
