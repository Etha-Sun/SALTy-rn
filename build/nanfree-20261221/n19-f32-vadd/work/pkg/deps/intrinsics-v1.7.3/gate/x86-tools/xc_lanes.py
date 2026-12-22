#!/usr/bin/env python3
"""xc_lanes.py <xcdir> <outfile> [tactic] [lemma...]: for every failing lemma of <xcdir>/status.json (or the given ones) run the generated proof with
the closing tactic replaced by <tactic> (default xfirst: show the first lane equation) and collect the open goals in <outfile>."""
import sys, os, json, subprocess, re
from concurrent.futures import ThreadPoolExecutor
HERE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(HERE, 'tools'))
from mk_orig import PK
ENV = '/srv/home/yuechunsun/tools/lean/.local/qcp/env-exec.sh'
FL = json.load(open('/srv/home/yuechunsun/tools/lean/.local/qcp/runtime/coq-flags.json'))['flags']
d = os.path.abspath(sys.argv[1]); outf = sys.argv[2]
tac = sys.argv[3] if len(sys.argv) > 3 else 'xfirst'
want = sys.argv[4:]
man = json.load(open(os.path.join(d, 'xc_manifest.json')))
st = json.load(open(os.path.join(d, 'status.json')))
files = [f for f in man['files'] if (f['lemma'] in want if want else st.get(f['file'], 0) != 0)]


def one(f):
    t = open(os.path.join(d, f['file'])).read()
    t = t.replace('xclose', tac)
    if ' Qed.' not in t:
        return f['lemma'], 'no Qed in file (non-standard proof)'
    i = t.index(' Qed.')
    t = t[:i] + ' Show. Abort.' + t[i + 5:]
    p = os.path.join(d, 'TL_%s.v' % f['lemma'])
    open(p, 'w').write(t)
    nss = sorted(set(ns for _, ns, _ in PK[f['pk']][1]))
    qs = ['-Q', d, 'X86Lib']
    for ns in nss:
        qs += ['-Q', os.path.join(HERE, 'scratch', 'orig', f['pk'], ns), ns]
    try:
        r = subprocess.run(['timeout', '-s', 'KILL', '120', 'prlimit', '--as=34359738368', ENV] + FL + qs + [p], capture_output=True, text=True, cwd=d)
        out = r.stdout + r.stderr
    except Exception as ex:
        out = str(ex)
    lines = out.split('\n')
    keep = [l for l in lines if not (re.match(r'^  H\d* :', l))]
    return f['lemma'], '\n'.join(keep)[-1800:]


with ThreadPoolExecutor(32) as ex, open(outf, 'w') as o:
    for lem, out in ex.map(one, files):
        o.write('=== %s\n%s\n' % (lem, out))
print('wrote', outf, len(files))
