#!/usr/bin/env python3
"""dev: gen_manual.py <vlen> [explore wit ...] : build v<vlen>/out/kernel_proof_manual_gen.v.
Every main entail_wit / return_wit lemma gets: unfold; right; intros <binder names parsed from the goal>; <body from proofs_manual.py>.
`explore` mode: bodies are replaced by `entailer!. Show.` + Abort for the listed witnesses (to look at the remaining goals)."""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proofs_manual_rvv import PROOFS  # noqa: E402

V = sys.argv[1]
EXPLORE = False
ONLY = set()
TRIAL = set()
out = Path(sys.argv[2])
stub = (out / 'kernel_proof_manual.stub.v').read_text()
G = (out / 'kernel_goal.v').read_text()
head = stub[:stub.index('Lemma proof_of_')]
head = re.sub(r'From \w+ Require Import kernel_proof_auto\.\n', '', head)
head += 'Require Import UnRvvModel%s.Model.\nFrom UnpoolSpec Require Import UnTac UnpoolLemmas.\n\n' % V


def second(goal):
    m = re.search(r'Definition %s :=\s*\n(.*?)(?=\nDefinition )' % goal, G, re.S)
    parts = re.split(r'\n\)\s*\\/\s*\n\(', m.group(1))
    return parts[-1]


body = []
for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', stub):
    name, vc, goal = m.groups()
    key = re.sub(r'^xnn_x32_unpool_ukernel__rvv_', '', vc)
    if 'split_goal' in vc:
        continue
    t = second(goal)
    bind = re.match(r'\s*forall (.*?) ,\n', t, re.S)
    names = re.findall(r'\((\w+)\s*:', bind.group(1)) if bind else []
    intro = 'intros ' + ' '.join(names) + '.' if names else ''
    if EXPLORE:
        if key not in ONLY:
            continue
        body.append('Lemma %s : %s.\nProof. unfold %s. right. %s\n  entailer!.\n  Show.\nAbort.\n' % (name, goal, goal, intro))
        continue
    if key not in PROOFS:
        body.append('Lemma %s : %s.\nProof. Admitted.\n' % (name, goal))
        continue
    if TRIAL and key in TRIAL:
        body.append('Lemma %s : %s.\nProof. unfold %s. right. %s\n%s\n  Show.\nAbort.\n' % (name, goal, goal, intro, PROOFS[key].replace('@L@', str({128: 32, 256: 64, 512: 128}[int(V)]))))
        continue
    body.append('Lemma %s : %s.\nProof. unfold %s. right. %s\n%s\nQed.\n' % (name, goal, goal, intro, PROOFS[key].replace('@L@', str({128: 32, 256: 64, 512: 128}[int(V)]))))
(out / 'kernel_proof_manual_gen.v').write_text(head + '\n'.join(body))
print('generated', len(body))
