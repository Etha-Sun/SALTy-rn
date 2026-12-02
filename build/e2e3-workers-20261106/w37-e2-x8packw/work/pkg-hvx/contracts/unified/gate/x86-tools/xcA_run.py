#!/usr/bin/env python3
"""xcA_run.py [--final] [--show] lemma... : build drafts from tools/xcA_proofs.py and compile them in parallel (<=16)"""
import sys, os, subprocess, importlib, re
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
import xcA_mk, xcA_proofs, xcA_proofs2, xcA_proofs3, xcA_proofs4
args = sys.argv[1:]
final = '--final' in args
show = '--show' in args
names = [a for a in args if not a.startswith('--')]
if names == ['ALL']:
    from xcA_names import NAMES
    names = [n for n in NAMES if n in xcA_proofs.PROOFS]
def one(n):
    helpers, tac = xcA_proofs.get(n)
    if show:
        tac = tac.rstrip()
        assert tac.endswith('.')
    pk = xcA_mk.build(n.split('@')[0], helpers, tac, final, n.replace('@', '_'))
    if final:
        return n, 'final written', ''
    path = os.path.join(xcA_mk.XD, 'draft_%s.v' % n.replace('@', '_'))
    if show:
        t = open(path).read()
        i = t.rindex('\nQed.')
        t = t[:i] + '\nShow. Abort.' + t[i + 5:]
        open(path, 'w').write(t)
    r = subprocess.run(['python3', os.path.join(HERE, 'tools', 'xcA_one.py'), path, pk, '30000'], capture_output=True, text=True)
    open(os.path.join(xcA_mk.XD, 'out_%s.txt' % n), 'w').write(r.stdout + r.stderr)
    return n, r.stdout.split('\n')[0], r.stdout + r.stderr
with ThreadPoolExecutor(12) as ex:
    for n, rc, out in ex.map(one, names):
        print('=====', n, rc)
        if rc != 'rc 0' or show:
            print(out[:300])
