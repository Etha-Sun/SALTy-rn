#!/usr/bin/env python3
"""Generate SpecFinal.v of the spec unit: `Module Checked : CvtBridge.flat_goal.VC_Correct` fed by the hand proofs of spec_proof.v,
plus Print Assumptions of every field and strategy correctness lemma.
usage: gen_spec_final.py <flat_goal.v> <strategy_goal.v> <out SpecFinal.v>"""
import re, sys

goal = open(sys.argv[1]).read()
sg = open(sys.argv[2]).read()
mt = goal[goal.index('Module Type VC_Correct'):]
fields = re.findall(r'^\s*Axiom (proof_of_\S+) : (\S+)\.', mt, re.M)
defs = set(re.findall(r'^Definition ((?:compare_outputs|equivalent)_\S+) :=', goal, re.M))
assert fields and all(ty in defs for _, ty in fields), 'field type is not a Definition of the goal file'
strat = sorted(set(re.findall(r'cvt_array_strategy(\d+)_correctness', sg)), key=int)
t = ['Require Import CvtBridge.flat_goal.', 'Require CvtBridge.spec_proof.', 'Require CvtRvv.cvt_array_strategy_proof.',
     'Module Checked : CvtBridge.flat_goal.VC_Correct.', '  Include CvtRvv.cvt_array_strategy_proof.']
for n, ty in fields:
    t.append('  Definition %s : %s := CvtBridge.spec_proof.%s.' % (n, ty, n))
t.append('End Checked.')
t += ['Print Assumptions Checked.%s.' % n for n, _ in fields]
t += ['Print Assumptions Checked.cvt_array_strategy%s_correctness.' % i for i in strat]
open(sys.argv[3], 'w').write('\n'.join(t) + '\n')
print('fields', len(fields), 'strategies', len(strat))
