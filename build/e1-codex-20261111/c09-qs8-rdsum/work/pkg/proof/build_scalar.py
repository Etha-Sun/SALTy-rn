#!/usr/bin/env python3
import argparse,json,re,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False); rec=[]
ENV=R/'.local/qcp/env-exec.sh'; flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(D),'ScalarHelpers']
def run(label,cmd):
 t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True)
 (D/(label+'.log')).write_text(r.stdout+r.stderr);rec.append(dict(label=label,command=cmd,rc=r.returncode,seconds=time.monotonic()-t));return r.returncode
rc=run('qcp',['timeout','120',str(ENV),'qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/scalar_helpers.c'),'--coq-output-dir='+str(D),'--coq-logic-path=ScalarHelpers'])
if rc==0:
 auto=D/'scalar_helpers_proof_auto.v';s=auto.read_text();s=s.replace('Proof. Admitted.','Proof. unfold min_return_wit_1, min_return_wit_2, doz_safety_wit_1, doz_return_wit_1, doz_return_wit_2; intros; pre_process; entailer!. Qed.')
 # One fixed tactic per obligation; no Coq timeout / timed branch selection.
 s=s.replace('Lemma proof_of_min_return_wit_2 : min_return_wit_2.\nProof. unfold min_return_wit_1, min_return_wit_2, doz_safety_wit_1, doz_return_wit_1, doz_return_wit_2; intros; pre_process; entailer!. Qed.', 'Lemma proof_of_min_return_wit_2 : min_return_wit_2.\nProof. unfold min_return_wit_2; intros; rewrite <- derivable1_orp_intros1; entailer!. Qed.')
 auto.write_text(s)
 names=re.findall(r'Lemma (proof_of_\w+)\s*:',s)
 final='From ScalarHelpers Require Import scalar_helpers_goal scalar_helpers_proof_auto.\nModule Checked <: VC_Correct.\nInclude scalar_helpers_proof_auto.\nEnd Checked.\n'+''.join('Print Assumptions Checked.'+n+'.\n' for n in names)
 (D/'Final.v').write_text(final)
 for name in ['scalar_helpers_goal.v','scalar_helpers_proof_auto.v','Final.v']:
  rc=run(name,['timeout','120','prlimit','--as=34359738368','--',str(ENV),*flags,name])
  if rc:break
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,passed=rc==0,records=rec),indent=2)+'\n')
for r in rec:print(r['label'],r['rc'])
raise SystemExit(rc)
