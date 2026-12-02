#!/usr/bin/env python3
"""build_eq.py <vlen> [--gen] [--qcp] [--goal] [--prove]: x64 equivalence unit (AVX vs RVV) for the VLEN: generate unit, QCP, compile goal, prove all VCs.
Directory: x64/eq (gen<vlen>/, logic path XtEq64_<vlen>)."""
import re
import subprocess
import sys
from pathlib import Path

E = Path(__file__).resolve().parent
W = E.parents[1]
R = Path('/srv/home/yuechunsun/tools/lean')
vlen = sys.argv[1]
steps = set(a for a in sys.argv[2:] if a.startswith('--'))
if not steps:
    steps = {'--gen', '--qcp', '--goal', '--prove'}
d = E / ('gen' + vlen)
d.mkdir(exist_ok=True)
logic = 'XtEq64_' + vlen
mod = 'eq%s_goal' % vlen


def cqg(f, t=3000):
    r = subprocess.run(['bash', str(W / 'x64/cqg64.sh'), str(d), logic, f, str(t)], capture_output=True, text=True)
    return r.returncode, r.stdout + r.stderr


if '--gen' in steps:
    subprocess.run(['python3', str(E / 'gen_equiv_x64.py'), vlen, str(E / 'spec.c'), str(W / 'x64/dev/avx/u1.c'), str(W / ('x64/dev/rvv64/u%s.c' % vlen)), str(E / ('eq%s.c' % vlen))], check=True)
if '--qcp' in steps:
    r = subprocess.run(['timeout', '900', str(R / '.local/qcp/env-exec.sh'), 'qcp', '--arch=64', '--endian=little', '--no-float-finite-vc', '--no-exec-info', '--input-file=' + str(E / ('eq%s.c' % vlen)),
                        '--coq-output-dir=' + str(d), '--coq-logic-path=' + logic], cwd=E, capture_output=True, text=True)
    (E / ('qcp%s.log' % vlen)).write_text(r.stdout + r.stderr)
    print('qcp rc', r.returncode, 'Successfully finished' in r.stdout)
if '--goal' in steps:
    rc, out = cqg(mod + '.v', 900)
    print('goal rc', rc, out[-200:])
if '--prove' in steps:
    t = (d / (mod + '.v')).read_text()
    hdr = t.split('(*----- Function')[0]
    axioms = re.findall(r'^Axiom proof_of_(\S+) :', t, re.M)
    auxdefs = set(re.findall(r'^Definition (\w+_aux) :=', t, re.M))
    A = ('first [ (left; intros; subst; entailer_with ltac:(lia); try assumption; fail) | (intros; subst; entailer_with ltac:(lia); try assumption; fail) | '
         '(right; intros; subst; entailer_with ltac:(lia); try assumption; fail) ]')
    RET2 = ('left; intros; subst; vc_so; prop_apply (xt_full_length PA (xt_nout 8 BW BH OS) (xt_result 8 IN OLD1 BW BH IS OS)); Intros; '
            'prop_apply (xt_full_length PB (xt_nout 8 BW BH OS) (xt_result 8 IN OLD2 BW BH IS OS)); Intros; '
            'unfold xt_result in *; rewrite Zlength_xt_part in *; '
            'Exists (xt_part 8 1 IN OLD1 BW BH IS OS BW 0); Exists (xt_part 8 1 IN OLD2 BW BH IS OS BW 0); entailer_with ltac:(lia); '
            'first [ (apply (xt_result_related 8 IN OLD1 OLD2 BW BH IS OS); lia) | assumption | lia ]')
    body = [hdr, 'From %s Require Import %s.\nFrom XtLib Require Import XtLemmas XtMemB XtEq XtRvvAuto XtRvvAuto2 XtRvvAlt.\n' % (logic, mod)]
    for ax in axioms:
        if ax.endswith('_pure'):
            tac = A
        elif ax + '_aux' in auxdefs:
            tac = 'intros Hp; unfold %s_aux; %s' % (ax, A)
        elif 'return_wit' in ax:
            tac = RET2
        else:
            tac = 'intros Hp; ' + A
        body.append('Lemma proof_of_%s : %s.\nProof. unfold %s. timeout 600 (%s).\nQed.\n' % (ax, ax, ax, tac))
    (d / 'pfe.v').write_text('\n'.join(body))
    rc, out = cqg('pfe.v', 3000)
    print('prove rc', rc, out[:3000])
