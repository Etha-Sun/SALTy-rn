#!/usr/bin/env python3
"""Generate the proof files of the AVX x64 unit (Qed, no Admitted; tactics from dev/avx/master.py keys), compile them in parallel with caching,
then the Checked module + Print Assumptions.  usage: gen_proofs_avx.py [--jobs N] [--chunk K] [--tmo S]
Outputs dev/avx/gen_u1/pfa_<k>.v, FinalA.v; logs dev/avx/proofs_u1.log, final_u1.log"""
import json
import re
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

W = Path(__file__).resolve().parents[1]
D = W / 'x64/dev/avx'
sys.path.insert(0, str(D))
import avx_tacs
import master as M

R = Path('/srv/home/yuechunsun/tools/lean')
a = sys.argv[1:]
jobs = int(a[a.index('--jobs') + 1]) if '--jobs' in a else 16
chunk = int(a[a.index('--chunk') + 1]) if '--chunk' in a else 4
tmo = int(a[a.index('--tmo') + 1]) if '--tmo' in a else 500
g = D / 'gen_u1'
goal = (g / 'u1_exp_goal.v').read_text()
hdr = goal.split('(*----- Function')[0]
names = M.names
imports = ('From XtAvxU_u1 Require Import u1_exp_goal.\n'
           'From XtLib Require Import XtLemmas XtPhase XtMemE XtOuter XtMemB XtRvvStride XtRvvMin XtRvvAlt XtRvvUl XtRvvAuto XtRvvAuto2 XtRvvAuto3 XtX86Bits XtX86Chain XtX86Aux XtX86Aux2 XtX86Rd XtX86Net XtX86Col.\n'
           'From XtLibG Require Import XtI64Mask XtAvxCol XtAvxMask XtAvxChain XtAvxStore XtAvxBits XtAvxAux2 XtAvxAuto XtAvxEnt XtAvxEnt2 XtAvxEnt3 XtAvxLoop XtAvxEnt4 XtAvxEnt5 XtAvxEnt6 XtAvxTail XtAvxEnt7 XtAvxEnt8.\n')
flags = json.loads((R / '.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
P = W / 'proof/coq'


def lemma(n):
    k = M.key_of(n)
    tac = avx_tacs.TACS.get(k, k).replace('{NAME}', n)
    return 'Lemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (n, n, n, tac)


def coqc(f, t):
    cmd = ['timeout', str(t), 'prlimit', '--as=34359738368', str(R / '.local/qcp/env-exec.sh'), 'coqc'] + flags + [
        '-R', str(P / 'XtLib'), 'XtLib', '-R', str(P / 'VektoSpec'), 'VektoSpec', '-R', str(P / 'VektoRvv'), 'VektoRvv', '-R', str(P / 'X86Lib'), 'X86Lib',
        '-R', str(P / 'CommonLib'), 'CommonLib', '-R', str(W / 'x64/coq/XtLibG'), 'XtLibG', '-R', str(D / 'strat_out'), 'XtP', '-R', str(g), 'XtAvxU_u1', f]
    r = subprocess.run(cmd, cwd=g, capture_output=True, text=True)
    return r.returncode, (r.stdout + r.stderr)


chunks = [names[i:i + chunk] for i in range(0, len(names), chunk)]
files = []
for k, c in enumerate(chunks):
    f = 'pfa_%d.v' % k
    txt = hdr + '\n' + imports + '\n' + '\n'.join(lemma(n) for n in c)
    if not (g / f).exists() or (g / f).read_text() != txt:
        (g / f).write_text(txt)
    files.append(f)


def build(f):
    vo = g / (f[:-2] + '.vo')
    if vo.exists() and vo.stat().st_mtime > (g / f).stat().st_mtime:
        return f, 0, 'cached'
    rc, out = coqc(f, tmo)
    return f, rc, out


with ThreadPoolExecutor(jobs) as ex:
    res = list(ex.map(build, files))
bad = [(f, o[-800:]) for f, rc, o in res if rc != 0]
log = D / 'proofs_u1.log'
log.write_text('\n'.join('%s rc=%d' % (f, rc) for f, rc, _ in res) + '\n' + '\n'.join('--- %s\n%s' % b for b in bad) + '\n')
print('built %d files, %d not built; log %s' % (len(files), len(bad), log))
if not bad:
    fin = ['From XtAvxU_u1 Require Import u1_exp_goal.'] + ['From XtAvxU_u1 Require Import %s.' % f[:-2] for f in files]
    fin.append('Module Checked : VC_Correct.')
    fin.append('  Include xt_x86_strategy_proof.')
    fin += ['  Include %s.' % f[:-2] for f in files]
    fin.append('End Checked.')
    fin += ['Print Assumptions Checked.proof_of_%s.' % n for n in names]
    (g / 'FinalA.v').write_text(hdr + '\n' + '\n'.join(fin) + '\n')
    rc, out = coqc('FinalA.v', 3000)
    (D / 'final_u1.log').write_text(out)
    print('Final rc=%d' % rc)
