"""master.py <stem> [--jobs N] [--only regex] [--key K]: compile each VC of the unit with its tactic key (default: g0); writes master_<stem>.json (vc -> [key, ok, message])"""
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

d = Path(__file__).resolve().parent
sys.path.insert(0, str(d))
import x8_tacs

stem = sys.argv[1]
PRE = 'xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2_'
goal = (d / ('gen_' + stem) / (stem + '_exp_goal.v')).read_text()
names = re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)
a = sys.argv[2:]
jobs = int(a[a.index('--jobs') + 1]) if '--jobs' in a else 12
only = re.compile(a[a.index('--only') + 1]) if '--only' in a else None
fixed = a[a.index('--key') + 1] if '--key' in a else None


def one(n):
    k = fixed or x8_tacs.key_of(n.replace(PRE, ''))
    tac = x8_tacs.TACS.get(k, k)
    r = subprocess.run(['python3', str(d / 'probe_one.py'), stem, n, tac], capture_output=True, text=True)
    return n, k, r.returncode == 0, (r.stdout + r.stderr).strip()[-250:]


out = d / ('master_%s.json' % stem)
old = json.loads(out.read_text()) if out.exists() else {}
redo = '--redo' in a
budget = float(a[a.index('--budget') + 1]) if '--budget' in a else 1e9
import time
T0 = time.time()
sel = [n for n in names if (not only or only.search(n)) and (redo or not old.get(n.replace(PRE, ''), [0, False])[1])]
import threading
lock = threading.Lock()


def one_b(n):
    left = budget - (time.time() - T0)
    if left < 60:
        return n, None, None, 'skipped (budget)'
    import os
    os.environ['XT_TMO'] = str(int(min(int(os.environ.get('XT_CAP', '900')), left - 20)))
    r = one(n)
    with lock:
        cur = json.loads(out.read_text()) if out.exists() else {}
        cur[r[0].replace(PRE, '')] = [r[1], r[2], r[3]]
        out.write_text(json.dumps(cur, indent=1, sort_keys=True))
    return r


with ThreadPoolExecutor(jobs) as ex:
    res = [r for r in ex.map(one_b, sel) if r[2] is not None]
bad = [(n, k, m) for n, k, ok, m in res if not ok]
print('ok %d / %d (of %d selected)' % (len(res) - len(bad), len(res), len(sel)))
for n, k, m in bad:
    print('FAIL', n.replace(PRE, ''), k, m.replace('\n', ' | ')[:160])
