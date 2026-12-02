#!/usr/bin/env python3
"""equiv_proofs.py <outdir> : replace the `Admitted` stubs of the equivalence unit's proof_auto / proof_manual by explicit proofs
(all five obligations are shallow: the call preconditions follow from the Require, the final one is outputs_related x x)."""
import re
import sys
from pathlib import Path

out = Path(sys.argv[1])
G = (out / 'equiv_goal.v').read_text()


def make(kind):
    stub = (out / ('equiv_proof_%s.stub.v' % kind)).read_text()
    head = stub[:stub.index('Lemma proof_of_')]
    head = re.sub(r'From \w+ Require Import equiv_proof_auto\.\n', '', head)
    head += 'From VektoSpec Require Import Observation.\n\n'
    body = []
    for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', stub):
        name, vc, goal = m.groups()
        if 'split_goal' in vc:
            continue
        if goal == 'equivalent_return_wit_1':
            proof = 'unfold %s. right. intros. entailer!; (try (unfold outputs_related; reflexivity)).' % goal
        elif goal.endswith('_pure'):
            proof = 'unfold %s. intros. pre_process; (try entailer!).' % goal
        else:
            proof = 'unfold %s, %s_aux. intros _. intros. pre_process; (try entailer!).' % (goal, goal)
        body.append('Lemma %s : %s.\nProof. %s\nQed.\n' % (name, goal, proof))
    (out / ('equiv_proof_%s.v' % kind)).write_text(head + '\n'.join(body))


make('auto')
make('manual')
