#!/usr/bin/env python3
"""dev: gen_auto.py <vlen> [dev] : replace the `Proof. Admitted.` stubs of kernel_proof_auto.v by explicit proofs."""
import re
import sys
from pathlib import Path

V = sys.argv[1]
DEV = False
out = Path(sys.argv[2])
stub = (out / 'kernel_proof_auto.stub.v').read_text()
G = (out / 'kernel_goal.v').read_text()
head = stub[:stub.index('Lemma proof_of_')]
head += 'Require Import UnRvvModel%s.Model.\nFrom UnpoolSpec Require Import UnTac.\n\n' % V
# one sentence: every step is applied to all goals left by the previous one (pre_process may already close a goal)
TAC = 'try (unfold UndefStructPredvuint32m8_t; csimpl); try (entailer!); vc_loop'
body = []
for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', stub):
    name, vc, goal = m.groups()
    if vc.endswith('_pure'):
        pre = 'unfold %s.' % goal
    elif 'partial_solve_wit' in vc and ('Definition %s_aux ' % goal) in G:
        pre = 'unfold %s, %s_aux. intros _.' % (goal, goal)
    else:
        pre = 'unfold %s.' % goal
    gm = re.search(r'Definition %s(?:_aux)? :=.*?(?=\nDefinition |\nModule Type)' % re.escape(goal), G, re.S)
    gtxt = gm.group(0) if gm else ''
    ex = re.search(r'\|--\s*\n\s*EX ((?:\(\w+: Z\)\s*)+),', gtxt)
    seq = 'intros; pre_process; '
    if ex:
        names = [re.sub(r'_\d+$', '', n) for n in re.findall(r'\((\w+): Z\)', ex.group(1))]
        seq += 'Exists %s; ' % ' '.join(names)
    if 'partial_solve_wit' in vc and re.search(r'\|--.*PtrArray\.missing_i', gtxt, re.S):
        seq += 'vc_ptr; try (rewrite sizeof_ptr); try (rewrite Z.mul_0_l, Z.add_0_r); '
    seq += TAC
    if DEV:
        body.append('Lemma %s : %s.\nProof. %s %s; try (idtac "FAILED %s"; admit).\nAdmitted.\n' % (name, goal, pre, seq, vc))
    else:
        body.append('Lemma %s : %s.\nProof. %s %s.\nQed.\n' % (name, goal, pre, seq))
(out / 'kernel_proof_auto_gen.v').write_text(head + '\n'.join(body))
print('generated', len(body))
