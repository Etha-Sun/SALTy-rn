#!/usr/bin/env python3
"""Generate the proof files of the x24 SSSE3 unit (Qed, no Admitted; tactics from tacs24.TACS via tacs24.key_of), compile them in parallel,
then the Checked module with Print Assumptions.
usage: gen_proofs24s.py <stem> [--jobs N] [--chunks K] [--tmo S] [--only regex]
Outputs gen_<stem>/pfx_<k>.v, FinalX.v; logs proofs_<stem>.log, final_<stem>.log"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from common24 import *  # noqa
import tacs24

a = sys.argv[1:]
stem = a[0]
jobs = int(a[a.index('--jobs') + 1]) if '--jobs' in a else 16
nchunk = int(a[a.index('--chunks') + 1]) if '--chunks' in a else jobs * 3
tmo = int(a[a.index('--tmo') + 1]) if '--tmo' in a else 7200
only = re.compile(a[a.index('--only') + 1]) if '--only' in a else None
g, hdr, imports = header(stem)
axioms = vc_names(stem)
lemmas = []
for ax in axioms:
    if only and not only.search(ax):
        continue
    short = ax[len(PRE):] if ax.startswith(PRE) else ax
    key = tacs24.key_of(short)
    tac = tacs24.TACS.get(key, key).replace('{NAME}', ax)
    lemmas.append((ax, 'Lemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (ax, ax, ax, tac)))
nchunk = min(nchunk, len(lemmas))
chunks = [lemmas[i::nchunk] for i in range(nchunk)]
files = []
for k, c in enumerate(chunks):
    f = 'pfx_%d.v' % k
    txt = hdr + '\n' + imports + OPQ + '\n' + '\n'.join(t for _, t in c)
    if not (g / f).exists() or (g / f).read_text() != txt:
        (g / f).write_text(txt)
    files.append(f)


def coqc(f, t):
    r = subprocess.run(coq_cmd(g, stem, f, t, 68719476736), cwd=g, capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


def build(f):
    vo = g / (f[:-2] + '.vo')
    if vo.exists() and vo.stat().st_mtime > (g / f).stat().st_mtime:
        return f, 0, 'cached'
    rc, out = coqc(f, tmo)
    return f, rc, out


with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(build, files))
bad = [(f, o[-1200:]) for f, rc, o in res if rc != 0]
log = d / ('proofs_%s.log' % stem)
log.write_text('\n'.join('%s rc=%d' % (f, rc) for f, rc, _ in res) + '\n' + '\n'.join('--- %s\n%s' % b for b in bad) + '\n')
print('built %d files, %d failed; log %s' % (len(files), len(bad), log))
if not bad and not only:
    fin = ['From XtX24u_%s Require Import %s_exp_goal.' % (stem, stem)] + ['From XtX24u_%s Require Import %s.' % (stem, f[:-2]) for f in files]
    fin.append('Module Checked : VC_Correct.')
    fin.append('  Include xt_x86_strategy_proof.')
    fin += ['  Include %s.' % f[:-2] for f in files]
    fin.append('End Checked.')
    fin += ['Print Assumptions Checked.proof_of_%s.' % n for n in axioms]
    (g / 'FinalX.v').write_text(hdr + '\n' + '\n'.join(fin) + '\n')
    rc, out = coqc('FinalX.v', 7200)
    (d / ('final_%s.log' % stem)).write_text(out)
    print('Final rc=%d' % rc)
