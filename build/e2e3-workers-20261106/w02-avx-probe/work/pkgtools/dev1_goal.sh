#!/usr/bin/env bash
# Development: compile the new unit goal against the libs of probe/p10/b4 and try vc_auto on the `equivalent` VCs.
set -uo pipefail
W=/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work
cd $W
B=$W/dev1/b
rm -rf $B; mkdir -p $B/Probe
cp probe/p10/b4/*.v probe/p10/b4/*.vo $B/
mkdir -p $B/Spec $B/Bridge; cp f32-vabs-avx-v2/spec/observation.v $B/Spec/Observation.v; cp f32-vabs-avx-v2/proof/bridge/Refl.v $B/Bridge/Refl.v; bash pkgtools/coqc2.sh $B $B/Spec/Observation.v $B/Bridge/Refl.v 2>&1 | grep -v "^Warning\|previously bound\|overriding\|^/srv"; cp dev1/o/vabs_unit_exp_goal.v dev1/o/vabs_unit_exp_goal_check.v $B/Probe/
bash pkgtools/coqc2.sh $B $B/Probe/vabs_unit_exp_goal.v 2>&1 | grep -v "^Warning\|previously bound\|overriding\|^/srv" | tail
echo GOAL-DONE
python3 - <<'EOF'
import re
W = '/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w02-avx-probe/work'
S = open(W + '/dev1/o/vabs_unit_exp_proof_auto.v').read()
head = S[:S.index('Lemma proof_of_')]
head += "From AvxShim Require Import AvxArray AvxWin AvxLoop AvxWide.\nFrom AvxShim Require Import AvxAuto.\n\n"
body = []
for m in re.finditer(r'Lemma (proof_of_(\w+)) : (\w+)\.\nProof\. Admitted\. *\n', S):
    name, vc, goal = m.groups()
    if not vc.startswith('equivalent'):
        continue
    if vc.endswith('_pure'):
        body.append('Lemma %s : %s.\nProof. unfold %s. first [ vc_auto | idtac "FAILED %s" ]. Admitted.\n' % (name, goal, goal, name))
    elif 'partial_solve_wit' in vc and vc.endswith('_aux') is False and False:
        pass
    else:
        body.append('Lemma %s : %s.\nProof. unfold %s. first [ vc_auto | idtac "FAILED %s" ]. Admitted.\n' % (name, goal, goal, name))
open(W + '/dev1/b/Probe/eqv_try.v', 'w').write(head.replace('From Probe Require Import vabs_unit_exp_goal.', 'From Probe Require Import vabs_unit_exp_goal.') + '\n'.join(body))
EOF
bash pkgtools/coqc2.sh $B $B/Probe/eqv_try.v 2>&1 | grep -v "^Warning\|previously bound\|overriding\|^/srv" | tail -30
echo TRY-DONE
