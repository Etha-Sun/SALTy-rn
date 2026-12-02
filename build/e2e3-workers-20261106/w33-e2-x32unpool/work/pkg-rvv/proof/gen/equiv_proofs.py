#!/usr/bin/env python3
"""dev: gen_proofs.py <vlen> : replace the `Admitted` stubs of the equivalence unit's proof_auto / proof_manual by explicit proofs
(all five obligations are shallow: the call preconditions follow from the Require, the final one is outputs_related x x)."""
import re
import sys
from pathlib import Path

V = sys.argv[1]
out = Path(sys.argv[2])
G = (out / 'equiv_goal.v').read_text()


def make(kind):
    stub = (out / ('equiv_proof_%s.stub.v' % kind)).read_text()
    head = stub[:stub.index('Lemma proof_of_')]
    head = re.sub(r'From \w+ Require Import equiv_proof_auto\.\n', '', head)
    head += 'From VektoSpec Require Import Observation.\nRequire Import UnRvvModel%s.Model.\n\n' % V
    body = []
    for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', stub):
        name, vc, goal = m.groups()
        if 'split_goal' in vc:
            continue
        if goal == 'equivalent_return_wit_1':
            proof = ('unfold %s. right. intros. entailer!; (try (unfold outputs_related; reflexivity)).' % goal)
        elif goal.endswith('_pure'):
            proof = 'unfold %s. intros. pre_process; (try entailer!); (try (unfold VLANES in *; assumption)).' % goal
        else:
            aux = goal + '_aux'
            proof = ('unfold %s, %s. intros _. intros. pre_process; (try entailer!); (try (unfold VLANES in *; assumption)).' % (goal, aux))
        body.append('Lemma %s : %s.\nProof. %s\nQed.\n' % (name, goal, proof))
    (out / ('equiv_proof_%s.v' % kind)).write_text(head + '\n'.join(body))


make('auto')
make('manual')
