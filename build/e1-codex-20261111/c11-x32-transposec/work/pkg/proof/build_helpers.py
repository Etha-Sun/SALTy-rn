#!/usr/bin/env python3
"""Compile the actual three scalar helper bodies' full QCP VC_Correct.
Successful partial-package checks return 3; this is not the final kernel gate.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root
ROOT=toolchain_root()
LIB=PKG/'contracts/unified'

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',required=True,type=int)
    ap.add_argument('--run-dir',required=True,type=Path)
    ap.add_argument('--goals',required=True,type=Path)
    ap.add_argument('--kernel-unit',action='store_true',help='prove the 13 helper fields from the actual full NEON goal')
    a=ap.parse_args();assert a.jobs==32
    d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir())
    d.mkdir(parents=True,exist_ok=True)
    for n in ['NeonLib','XtRvv','Helpers161']:(d/n).mkdir()
    shutil.copyfile(LIB/'neon/NeonLib.v',d/'NeonLib/NeonLib.v')
    shutil.copyfile(PKG/'proof/coq/XtRvv/NeonModel.v',d/'XtRvv/NeonModel.v')
    goal_source=a.goals/('neon_goal.v' if a.kernel_unit else 'helpers_goal.v')
    shutil.copyfile(goal_source,d/'Helpers161/helpers_goal.v')
    raw=(d/'Helpers161/helpers_goal.v').read_text()
    fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',raw)
    assert fields and all(x==y for x,y in fields)
    if a.kernel_unit:fields=[(x,y) for x,y in fields if not x.startswith('test_neon_')]
    assert len(fields)==13
    helper=(PKG/'proof/coq/XtRvv/HelperFacts.v').read_text()
    reused=helper[helper.index('Lemma xt_land_neg_pow'):]
    head='''From Coq Require Import ZArith List Lia String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel.
From Helpers161 Require Import helpers_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope sac.
'''
    proof=head+reused+'''\nModule CheckedHelpers : helpers_goal.VC_Correct.
'''
    if a.kernel_unit:proof=proof.replace('Module CheckedHelpers : helpers_goal.VC_Correct.', 'Module CheckedHelpers.')
    for name,_ in fields:
        proof+=f'Lemma proof_of_{name} : helpers_goal.{name}.\nProof.\n'
        proof+=f'  unfold helpers_goal.{name}.\n'
        if name=='round_down_po2_partial_solve_wit_2':
            proof+='  intros _. unfold helpers_goal.round_down_po2_partial_solve_wit_2_aux.\n'
        elif re.search(r'\)\s*\\/\s*\(',raw[raw.index('Definition '+name+' :='):].split('\n.')[0]):
            proof+='  left.\n'
        proof+='''  intros; subst.
  unfold xt_doz, xt_ispo2, xt_rd in *.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  end;
  try rewrite xt_land_neg2;
  entailer!.
Qed.
'''
    proof+='End CheckedHelpers.\n'
    proof+='Lemma eval_addr_expr_identity : eval_addr_expr = CNotation.eval_addr_expr. Proof. reflexivity. Qed.\n'
    proof+=''.join(f'Print Assumptions CheckedHelpers.proof_of_{n}.\n' for n,_ in fields)
    (d/'Checked.v').write_text(proof)
    flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    flags[0]=str(ROOT/'.local/qcp/runtime/bin/qcp-env')
    for n in ['NeonLib','XtRvv','Helpers161']:flags+=['-Q',str(d/n),n]
    env=os.environ.copy();env['PATH']=str(ROOT/'.local/qcp/coq-8.20.1/bin')+':'+env.get('PATH','')
    status=dict(command=sys.argv,jobs=a.jobs,scope='Scalar helpers only, full kernel pending',fields=len(fields),steps=[],rc=1)
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    for p in [d/'NeonLib/NeonLib.v',d/'XtRvv/NeonModel.v',d/'Helpers161/helpers_goal.v',d/'Checked.v']:
        cmd=['prlimit','--as=34359738368','--','timeout','600',*flags,str(p)]
        t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True)
        log=d/(p.stem+'.log');log.write_text(r.stdout+r.stderr)
        status['steps'].append(dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3),log=str(log)))
        (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
        if r.returncode:break
    else:
        output=(d/'Checked.log').read_text()
        allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
        names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',output,re.M))-{'Axioms'}
        # The generated reflexivity lemma above checks this exact short name
        # against its approved qualified constant in the same Coq context.
        names={'CNotation.eval_addr_expr' if n=='eval_addr_expr' else n for n in names}
        assert names<=allowed,(names-allowed)
        assert 'addr_of_arrow_field_inv' not in output
        status.update(rc=3,checked_helpers=True,assumptions=sorted(names))
    status['sha256']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [LIB/'SHA256SUMS',goal_source,PKG/'proof/coq/XtRvv/NeonModel.v',Path(__file__)]}
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps({k:status[k] for k in ['rc','fields','scope']}))
    return status['rc']
if __name__=='__main__':raise SystemExit(main())
