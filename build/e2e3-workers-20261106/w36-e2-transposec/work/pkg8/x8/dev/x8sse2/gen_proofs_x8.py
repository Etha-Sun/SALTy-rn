#!/usr/bin/env python3
"""Generate the proof files of the x8 SSE2 unit (Qed, no Admitted; tactics from x8_tacs.TACS via master.key_of), compile them in parallel,
then the Checked module with Print Assumptions.
usage: gen_proofs_x8.py <stem> [--jobs N] [--chunks K] [--tmo S] [--only regex]
Outputs gen_<stem>/pfx_<k>.v, FinalX.v; logs proofs_<stem>.log, final_<stem>.log"""
import json
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

d = Path(__file__).resolve().parent
sys.path.insert(0, str(d))
import x8_tacs  # noqa: E402
import x8_tacsE  # noqa: E402,F401  (registers the tactic keys of the tail)

W = d.parents[2]
R = Path('/srv/home/yuechunsun/tools/lean')
a = sys.argv[1:]
stem = a[0]
jobs = int(a[a.index('--jobs') + 1]) if '--jobs' in a else 16
nchunk = int(a[a.index('--chunks') + 1]) if '--chunks' in a else jobs * 3
tmo = int(a[a.index('--tmo') + 1]) if '--tmo' in a else 7200
only = re.compile(a[a.index('--only') + 1]) if '--only' in a else None
g = d / ('gen_' + stem)
goal = (g / (stem + '_exp_goal.v')).read_text()
hdr = goal.split('(*----- Function')[0]
src = (d / 'probe_one.py').read_text()
OPQ = eval(re.search(r"^OPQ = (.*)$", src, re.M).group(1))
IMPORTS = ('From XtX8u_%s Require Import %s_exp_goal.\n' % (stem, stem) +
           'From XtLib Require Import XtLemmas XtPhase XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3 XtX86Bits XtX86Chain XtX86Aux XtX86Aux2 XtX86Rd XtX86Net XtX86Col.\n'
           'From XtLibG Require Import XtAvxAuto.\n'
           'From XtLibG8 Require Import XtX8Net XtX8Fp XtX8Auto XtX8Cut XtX8Chain XtX8ChainU XtX8ChainW XtX8Sh XtX8Tl XtX8Tb XtX8Tc XtX8Td XtX8Cl XtX8Tm XtX8Tn XtX8To.\n')
flags = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
BLD = Path(os.environ.get('XT_BUILD', str(W)))
P = BLD / 'proof/coq'
PRE = 'xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2_'
axioms = re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)
lemmas = []
for ax in axioms:
    if only and not only.search(ax):
        continue
    short = ax[len(PRE):] if ax.startswith(PRE) else ax
    key = x8_tacs.key_of(short)
    tac = x8_tacs.TACS.get(key, key).replace('{NAME}', ax)
    lemmas.append((ax, 'Lemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (ax, ax, ax, tac)))
nchunk = min(nchunk, len(lemmas))
chunks = [lemmas[i::nchunk] for i in range(nchunk)]
files = []
for k, c in enumerate(chunks):
    f = 'pfx_%d.v' % k
    txt = hdr + '\n' + IMPORTS + OPQ + '\n' + '\n'.join(t for _, t in c)
    if not (g / f).exists() or (g / f).read_text() != txt:
        (g / f).write_text(txt)
    files.append(f)


def coqc(f, t):
    cmd = ['timeout', str(t), 'prlimit', '--as=68719476736', str(R / '.local/qcp/env-exec.sh'), 'coqc'] + flags + [
        '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
        '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x8/coq/XtLibG'), 'XtLibG', '-R', str(W / 'x8/coq/XtLibG8'), 'XtLibG8', '-R', str(d / 'strat_out'), 'XtP', '-R', str(g), 'XtX8u_' + stem, f]
    r = subprocess.run(cmd, cwd=g, capture_output=True, text=True)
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
    fin = ['From XtX8u_%s Require Import %s_exp_goal.' % (stem, stem)] + ['From XtX8u_%s Require Import %s.' % (stem, f[:-2]) for f in files]
    fin.append('Module Checked : VC_Correct.')
    fin.append('  Include xt_x86_strategy_proof.')
    fin += ['  Include %s.' % f[:-2] for f in files]
    fin.append('End Checked.')
    fin += ['Print Assumptions Checked.proof_of_%s.' % n for n in axioms]
    (g / 'FinalX.v').write_text(hdr + '\n' + '\n'.join(fin) + '\n')
    rc, out = coqc('FinalX.v', 7200)
    (d / ('final_%s.log' % stem)).write_text(out)
    print('Final rc=%d' % rc)
