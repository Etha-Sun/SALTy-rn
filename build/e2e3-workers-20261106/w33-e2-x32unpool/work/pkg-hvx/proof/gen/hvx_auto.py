#!/usr/bin/env python3
"""dev: gen_auto.py [dev] : replace the `Proof. Admitted.` stubs of the x86 unit's kernel_proof_auto.stub.v by explicit proofs."""
import re
import sys
from pathlib import Path

DEV = False
out = Path(sys.argv[1])
stub = (out / 'kernel_proof_auto.stub.v').read_text()
G = (out / 'kernel_goal.v').read_text()
head = stub[:stub.index('Lemma proof_of_')]
head += 'From HvxLib Require Import HvxStructModel HvxModel HvxMem HvxExt.\nFrom UnpoolSpec Require Import UnTac UnpoolLemmas UnpoolHvxLemmas.\n\n'
TAC = 'try (unfold UndefStructPredHVX_Vector; csimpl); try (entailer!); vc_loop_h'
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
        bound = re.findall(r'\((\w+): Z\)', re.match(r'\s*forall (.*?) ,\n', gtxt[gtxt.index('forall'):] + '\n', re.S).group(1)) if 'forall' in gtxt else []
        names = []
        for n in re.findall(r'\((\w+): Z\)', ex.group(1)):
            base = re.sub(r'_\d+$', '', n)
            cands = [b for b in bound if re.sub(r'_\d+$', '', b) == base]
            names.append(base if base in bound or not cands else cands[0])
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
