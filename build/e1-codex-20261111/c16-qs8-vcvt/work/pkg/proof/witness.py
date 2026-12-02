#!/usr/bin/env python3
"""Generate the exact QCP caller pure-precondition witness; heap scope is explicit."""
import argparse,json,re,subprocess,sys
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--unit-dir',type=Path,required=True);ap.add_argument('--support-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args()
 rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);sup=a.support_dir.resolve()
 g=(a.unit_dir/'flat_goal.v').read_text().split('Definition equivalent_partial_solve_wit_1_pure :=')[1].split('|--')[0]
 clauses=[]
 for m in re.finditer(r'\(PreH\d+ : ',g):
  i=m.end();j=i;depth=0
  while j<len(g):
   if g[j]=='(':depth+=1
   if g[j]==')':
    if depth==0:break
    depth-=1
   j+=1
  clauses.append(g[i:j])
 assert len(clauses)>=26
 vals={'batch_pre':'1','input_pre':'4096','output_a_pre':'65536','output_b_pre':'131072','params_pre':'262144','izp':'0','m':'256','ozp':'0','A':'([1;0;0;0;0;0;0;0]:list Z)','vf128':'(Z.min 64)','vf256':'(Z.min 128)','vf512':'(Z.min 256)'}
 txt=' /\\\n '.join(clauses)
 for k,v in vals.items():txt=re.sub(r'\b'+k+r'\b',v,txt)
 source='''From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
Require Import CvtModel observation.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma min_vsl : forall N, 0<N -> vsl_ok N (Z.min N).
Proof.
 intros N HN a Ha. unfold vsetvl_rel. destruct(Z_le_gt_dec a N).
 - left. rewrite Z.min_r by lia. auto.
 - rewrite Z.min_l by lia. destruct(Z_le_gt_dec (2*N) a).
   + right;right;auto.
   + right;left;lia.
Qed.
(* Exact pure conjuncts extracted from the actual generated caller VC. This
   establishes no ABI-specific heap existence theorem. Native C executions
   separately witness real disjoint storage and parameter initialization. *)
Definition caller_witness_pre : Prop := '''+txt+'''.
Theorem caller_witness : caller_witness_pre.
Proof.
 unfold caller_witness_pre. rewrite sizeof_char.
 repeat split; try lia; try (apply min_vsl;lia);
 try (unfold cvt_domain;lia); try (unfold cvt_input;repeat constructor;lia);try reflexivity.
Qed.
Theorem witness_output : cvt_values 0 256 0 [1]=[1].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions caller_witness.
Print Assumptions witness_output.
'''
 (rd/'Witness.v').write_text(source)
 l=json.loads((PKG/'ledger.json').read_text());root=Path(l['tools']['repo_root']);flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 cmd=list(map(str,['timeout','300','prlimit','--as=34359738368',root/'.local/qcp/env-exec.sh',*flags,'-Q',sup,'','-Q',sup/'neon','NeonLib','-Q',sup/'rvv','VektoRvv',rd/'Witness.v']))
 r=subprocess.run(cmd,capture_output=True,timeout=310);(rd/'Witness.log').write_bytes(r.stdout+r.stderr)
 (rd/'status.json').write_text(json.dumps(dict(argv=cmd,rc=r.returncode,pure_conjuncts=len(clauses),passed=r.returncode==0),indent=2)+'\n');return r.returncode
if __name__=='__main__':sys.exit(main())
