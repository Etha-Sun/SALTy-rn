#!/usr/bin/env python3
"""build_eq24.py <vlen> [--gen] [--qcp] [--goal] [--prove]: x24 equivalence unit (SSSE3 vs RVV) for the VLEN: generate unit, QCP, compile goal, prove all VCs (+ Checked module).
Directory: x8/eq (gen<vlen>/, logic path XtEq24_<vlen>)."""
import re
import subprocess
import sys
from pathlib import Path

E = Path(__file__).resolve().parent
W = E.parent
R = Path('/srv/home/yuechunsun/tools/lean')
vlen = sys.argv[1]
steps = set(a for a in sys.argv[2:] if a.startswith('--'))
if not steps:
    steps = {'--gen', '--qcp', '--goal', '--prove'}
d = E / ('gen' + vlen)
d.mkdir(exist_ok=True)
logic = 'XtEq24_' + vlen
mod = 'eq%s_goal' % vlen
SSE = W / 'dev/ssse3/u1.c'


def cqe(f, t=3000):
    r = subprocess.run(['bash', str(W / 'cqe24.sh'), str(d), logic, f, str(t)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


if '--gen' in steps:
    subprocess.run(['python3', str(E / 'gen_equiv_x24.py'), vlen, str(E / 'spec.c'), str(SSE), str(W / ('dev/rvv24/u%s.c' % vlen)), str(E / ('eq%s.c' % vlen))], check=True)
if '--qcp' in steps:
    r = subprocess.run(['timeout', '900', str(R / '.local/qcp/env-exec.sh'), 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(E / ('eq%s.c' % vlen)),
                        '--coq-output-dir=' + str(d), '--coq-logic-path=' + logic], cwd=E, capture_output=True, text=True)
    (E / ('qcp%s.log' % vlen)).write_text(r.stdout + r.stderr)
    print('qcp rc', r.returncode, 'Successfully finished' in r.stdout)
if '--goal' in steps:
    rc, out = cqe(mod + '.v', 900)
    print('goal rc', rc, out[-200:])
if '--prove' in steps:
    t = (d / (mod + '.v')).read_text()
    hdr = t.split('(*----- Function')[0]
    axioms = re.findall(r'^Axiom proof_of_(\S+) :', t, re.M)
    auxdefs = set(re.findall(r'^Definition (\w+_aux) :=', t, re.M))
    A = (E / 't_A.tac').read_text().strip()
    ENT1 = (E / 't_ent1.tac').read_text().strip()
    RET1 = (E / 't_ret1.tac').read_text().strip()
    body = [hdr, 'From %s Require Import %s.\nFrom XtLib Require Import XtLemmas XtMemB XtEq XtRvvAuto XtRvvAuto2 XtRvvAlt XtMemE XtRvvUl.\nFrom XtLibG8 Require Import XtX8Eq.\nFrom XtLibG24 Require Import XtX24Eq XtX24Geo.\n' % (logic, mod)]
    for ax in axioms:
        if ax.endswith('_pure'):
            tac = A
        elif ax + '_aux' in auxdefs:
            tac = 'intros Hp; unfold %s_aux; %s' % (ax, A)
        elif 'return_wit' in ax:
            tac = RET1
        elif 'entail_wit_1' == ax.split('equivalent_')[-1]:
            tac = ENT1
        else:
            tac = 'intros Hp; ' + A
        body.append('Lemma proof_of_%s : %s.\nProof. unfold %s. %s.\nQed.\n' % (ax, ax, ax, tac))
    (d / 'pfe.v').write_text('\n'.join(body))
    rc, out = cqe('pfe.v', 3000)
    print('prove rc', rc, out[:2000])
    if rc == 0:
        fin = ['From %s Require Import %s.' % (logic, mod), 'From %s Require Import pfe.' % logic, 'Module Checked : VC_Correct.', '  Include pfe.', 'End Checked.']
        fin += ['Print Assumptions Checked.proof_of_%s.' % a for a in axioms]
        (d / 'FinalE.v').write_text(hdr + '\n' + '\n'.join(fin) + '\n')
        rc2, out2 = cqe('FinalE.v', 3000)
        (E / ('final%s.log' % vlen)).write_text(out2)
        print('final rc', rc2)
