#!/usr/bin/env python3
"""dev: gen_manual.py [explore|trial wit ...] : build u/out/kernel_proof_manual_gen.v for the x86 unit (see ../rvv/gen_manual.py)."""
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from proofs_manual_x86 import PROOFS  # noqa: E402

MODE = ''
ONLY = set()
out = Path(sys.argv[1])
stub = (out / 'kernel_proof_manual.stub.v').read_text()
G = (out / 'kernel_goal.v').read_text()
head = stub[:stub.index('Lemma proof_of_')]
head = re.sub(r'From \w+ Require Import kernel_proof_auto\.\n', '', head)
head += 'Require Import UnX86Model.Model.\nFrom X86Lib Require Import X86Base X86Lib.\nFrom UnpoolSpec Require Import UnTac UnpoolLemmas UnpoolX86Lemmas.\n\n'


def second(goal, left=False):
    m = re.search(r'Definition %s :=\s*\n(.*?)(?=\nDefinition )' % goal, G, re.S)
    parts = re.split(r'\n\)\s*\\/\s*\n\(', m.group(1))
    return parts[0].lstrip().lstrip('(') if left else parts[-1]


body = []
for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', stub):
    name, vc, goal = m.groups()
    key = re.sub(r'^xnn_x32_unpool_ukernel__sse2_', '', vc)
    left = key in PROOFS and PROOFS[key].startswith('#LEFT')
    t = second(goal, left)
    bind = re.match(r'\s*forall (.*?) ,\n', t, re.S)
    names = re.findall(r'\((\w+)\s*:', bind.group(1)) if bind else []
    intro = 'intros ' + ' '.join(names) + '.' if names else ''
    if MODE == 'explore':
        if key in ONLY:
            body.append('Lemma %s : %s.\nProof. unfold %s. right. %s\n  entailer!.\n  Show.\nAbort.\n' % (name, goal, goal, intro))
        continue
    if key not in PROOFS:
        body.append('Lemma %s : %s.\nProof. Admitted.\n' % (name, goal))
        continue
    if MODE == 'trial' and key in ONLY:
        side = 'left' if left else 'right'
        body.append('Lemma %s : %s.\nProof. unfold %s. %s. %s\n%s\n  Show.\nAbort.\n' % (name, goal, goal, side, intro, PROOFS[key].replace('#LEFT\n', '')))
        continue
    side = 'left' if left else 'right'
    body.append('Lemma %s : %s.\nProof. unfold %s. %s. %s\n%s\nQed.\n' % (name, goal, goal, side, intro, PROOFS[key].replace('#LEFT\n', '')))
(out / 'kernel_proof_manual_gen.v').write_text(head + '\n'.join(body))
print('generated', len(body))
