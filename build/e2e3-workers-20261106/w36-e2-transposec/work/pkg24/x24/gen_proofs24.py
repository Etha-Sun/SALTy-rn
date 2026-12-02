#!/usr/bin/env python3
"""Generate the proof files of the x24 RVV unit (Qed, no Admitted) and compile them in parallel, then the Checked module.
usage: gen_proofs24.py <vlen> [--only regex] [--jobs N]   (VLEN 128 / 256 / 512; N = vlen / 8 lanes)"""
import os
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

W = Path(__file__).resolve().parents[1]
X = W / 'x24'
sys.path.insert(0, str(Path(__file__).resolve().parent))

args = sys.argv[1:]
vlen = args[0]
os.environ['XT_N'] = str(int(vlen) // 8)
import tacs24 as tacs

only = re.compile(args[args.index('--only') + 1]) if '--only' in args else None
jobs = int(args[args.index('--jobs') + 1]) if '--jobs' in args else 16
d = X / 'dev/rvv24' / ('gen' + vlen)
mod = 'u%s_exp_goal' % vlen
goal = (d / (mod + '.v')).read_text()
PFX = 'xnn_x24_transposec_ukernel__vlx1_rvv_'
axioms = re.findall(r'^Axiom proof_of_(\S+) :', goal, re.M)
hdr = goal.split('(*----- Function')[0]
imports = ('From XtRvv24_%s Require Import %s.\nFrom XtLib Require Import XtLemmas XtPhase XtRvvLane XtStrip XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3.\n'
           'From XtLibG Require Import XtRvvLaneG XtU8 XtVsseg3 XtVsseg3Auto.\n' % (vlen, mod))


def tactic(name):
    short = name.replace(PFX, '')
    if short.startswith('return_wit'):
        return tacs.RET
    if short.startswith('safety_wit'):
        return tacs.COMBO
    m = re.fullmatch(r'entail_wit_(\d+)', short)
    if m:
        key = {1: 'ent1', 2: 'ent2', 3: 'carve', 4: 'join', 5: 'phase', 6: 'end', 7: 'out', 8: 'next'}[int(m.group(1))]
        return tacs.TACS[key]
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
    r = subprocess.run(['bash', str(X / 'cqg24.sh'), str(d), 'XtRvv24_' + vlen, f, '7200'], capture_output=True, text=True)
    return f, r.returncode, (r.stdout + r.stderr)


with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(build, files))
bad = [(f, o[-900:]) for f, rc, o in res if rc != 0]
log = X / 'dev/rvv24' / ('proofs%s.log' % vlen)
log.write_text('\n'.join('%s rc=%d' % (f, rc) for f, rc, _ in res) + '\n' + '\n'.join('--- %s\n%s' % b for b in bad) + '\n')
print('built %d files, %d failed; log %s' % (len(files), len(bad), log))
if not bad and not only:
    fin = ['From XtRvv24_%s Require Import %s.' % (vlen, mod)] + ['From XtRvv24_%s Require Import %s.' % (vlen, f[:-2]) for f in files]
    fin.append('Module Checked : VC_Correct.')
    fin += ['  Include %s.' % f[:-2] for f in files]
    fin.append('End Checked.')
    fin += ['Print Assumptions Checked.proof_of_%s.' % a for a in axioms]
    (d / 'Final.v').write_text('\n'.join(fin) + '\n')
    r = subprocess.run(['bash', str(X / 'cqg24.sh'), str(d), 'XtRvv24_' + vlen, 'Final.v', '7200'], capture_output=True, text=True)
    (X / 'dev/rvv24' / ('final%s.log' % vlen)).write_text(r.stdout + r.stderr)
    print('Final rc=%d' % r.returncode)
