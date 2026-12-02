#!/usr/bin/env python3
"""Generate the real proof files of the x64 RVV unit (Qed, no Admitted) and compile them in parallel, then the Checked module.
usage: gen_proofs.py <vlen> [--only regex] [--jobs N]
Outputs dev/rvv16/gen<vlen>/pf_<k>.v, Final.v ; log dev/rvv16/proofs<vlen>.log"""
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

W = Path(__file__).resolve().parents[1]
X = W / 'x64'
sys.path.insert(0, str(Path(__file__).resolve().parent))
import os

args = sys.argv[1:]
vlen = args[0]
os.environ['XT_N'] = str(int(vlen) // 64)
import tacs64 as tacs

only = re.compile(args[args.index('--only') + 1]) if '--only' in args else None
if '--names' in args:
    wanted = set(Path(args[args.index('--names') + 1]).read_text().split())
    only = re.compile('^(' + '|'.join(re.escape(x) for x in sorted(wanted)) + ')$')
jobs = int(args[args.index('--jobs') + 1]) if '--jobs' in args else 16
d = X / 'dev/rvv64' / ('gen' + vlen)
mod = 'u%s_exp_goal' % vlen
goal = (d / (mod + '.v')).read_text()
PFX = 'xnn_x64_transposec_ukernel__vlx4_rvv_'
axioms = re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)
hdr = goal.split('(*----- Function')[0]
imports = 'From XtRvv64_%s Require Import %s.\nFrom XtLib Require Import XtLemmas XtPhase XtRvvLane XtStrip XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3.\nFrom XtLibG Require Import XtRvvLaneG XtStripG XtStrip2G XtRvvAuto3G.\n' % (vlen, mod)


def tactic(name):
    short = name.replace(PFX, '')
    t = lambda x: 'timeout %d (%s)' % (x[0], x[1])
    if short.startswith(('doz_return', 'min_return', 'return_wit')):
        return tacs.RET
    if short == 'doz_safety_wit_1':
        return 'intros; entailer!'
    if short.startswith('safety_wit'):
        return tacs.COMBO
    m = re.fullmatch(r'entail_wit_(\d+)(?:_(\d+))?', short)
    if m:
        n = int(m.group(1))
        if n == 1:
            return tacs.ENT1
        if n == 2:
            return tacs.ENT2
        if m.group(2):
            return tacs.ENT_PHASE
        if n == 25:
            return tacs.ENT_END
        if n == 26:
            return tacs.ENT_26
        if n == 27:
            return tacs.ENT_27
        return 'first [ ' + ' | '.join('timeout 300 (%s)' % x for x in (tacs.ENT_CARVE, tacs.ENT_JOIN, tacs.ENT_PHASE, tacs.ENT2)) + ' ]'
    if short.endswith('_pure'):
        return 'first [ (' + tacs.COMBO + ') | (left; ' + tacs.COMBO + ') | (right; ' + tacs.COMBO + ') ]'
    if short.startswith('partial_solve_wit_'):
        return 'AUXMAIN'
    raise ValueError(name)


lemmas = []
for ax in axioms:
    if only and not only.search(ax):
        continue
    full = ax
    tac = tactic(ax)
    if tac == 'AUXMAIN' and ('Definition %s_aux :=' % full) not in goal:
        w = 'first [ (' + tacs.AUX + ') | (left; ' + tacs.AUX + ') | (right; ' + tacs.AUX + ') ]'
        body = 'unfold %s. %s.' % (full, w)
    elif tac == 'AUXMAIN':
        aux = full + '_aux'
        body = 'unfold %s. intros Hpure. unfold %s. %s.' % (full, aux, 'first [ (' + tacs.AUX + ') | (left; ' + tacs.AUX + ') | (right; ' + tacs.AUX + ') ]')
    else:
        body = 'unfold %s. %s.' % (full, tac)
    lemmas.append((ax, 'Lemma proof_of_%s : %s.\nProof. %s\nQed.\n' % (ax, full, body)))

nchunk = min(jobs * 2, len(lemmas))
chunks = [lemmas[i::nchunk] for i in range(nchunk)]
files = []
for k, c in enumerate(chunks):
    f = 'pf_%d.v' % k
    (d / f).write_text(hdr + '\n' + imports + '\n' + '\n'.join(t for _, t in c))
    files.append(f)


def build(f):
    r = subprocess.run(['bash', str(X / 'cqg64.sh'), str(d), 'XtRvv64_' + vlen, f, '7200'], capture_output=True, text=True)
    return f, r.returncode, (r.stdout + r.stderr)


with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(build, files))
bad = [(f, o[-600:]) for f, rc, o in res if rc != 0]
log = X / 'dev/rvv64' / ('proofs%s.log' % vlen)
log.write_text('\n'.join('%s rc=%d' % (f, rc) for f, rc, _ in res) + '\n' + '\n'.join('--- %s\n%s' % b for b in bad) + '\n')
print('built %d files, %d failed; log %s' % (len(files), len(bad), log))
if not bad and not only:
    names = [PFX + 'x' for _ in ()]
    fin = ['From XtRvv64_%s Require Import %s.' % (vlen, mod)] + ['From XtRvv64_%s Require Import %s.' % (vlen, f[:-2]) for f in files]
    fin.append('Module Checked : VC_Correct.')
    fin += ['  Include %s.' % f[:-2] for f in files]
    fin.append('End Checked.')
    fin += ['Print Assumptions Checked.proof_of_%s.' % a for a in axioms]
    (d / 'Final.v').write_text('\n'.join(fin) + '\n')
    r = subprocess.run(['bash', str(X / 'cqg64.sh'), str(d), 'XtRvv64_' + vlen, 'Final.v', '7200'], capture_output=True, text=True)
    (X / 'dev/rvv64' / ('final%s.log' % vlen)).write_text(r.stdout + r.stderr)
    print('Final rc=%d' % r.returncode)
