#!/usr/bin/env python3
import argparse,json,re,shutil,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();U=Path(args.unit).resolve();NS='RsumPublic'+str(args.vlen);records=[]
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(S/'neon'),'NeonLib','-Q',str(S/'rvv'),'VektoRvv','-Q',str(S/'spec'),'Qs8Rsum','-Q',str(D),NS]
shutil.copy2(U/'kernel_goal.v' if(U/'kernel_goal.v').exists()else U/'flat_goal.v',D/'goal.v')
s=(D/'goal.v').read_text();actual=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',s,re.M));prefix=s[:s.index('(*----- Function')]
proof=prefix+'\nFrom '+NS+' Require Import goal.\n'
for name,goal in actual.items():
 expand=goal+(', '+goal+'_aux'if'Definition '+goal+'_aux' in s else'')
 proof+=f'Lemma {name} : {goal}.\nProof. unfold {expand};pre_process;entailer!;try lia. Qed.\n'
proof+='Module Checked <: goal.VC_Correct.\n'
for name in actual:proof+=f'Definition {name} := {name}.\n'
proof+='End Checked.\n'
for name in actual:proof+='Print Assumptions Checked.'+name+'.\n'
(D/'Final.v').write_text(proof);rc=0
for f in ['goal.v','Final.v']:
 cmd=['timeout','300','prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,str(D/f)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,cwd=D);(D/(f+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t));rc=r.returncode;print(f,rc,flush=True)
 if rc:print((r.stdout+r.stderr)[-1200:]);break
(D/'status.json').write_text(json.dumps(dict(command=[sys.executable,*sys.argv],records=records,whole_public_body_verified=rc==0,partial=True,whole_kernel_verified=False,rc=1 if rc else 3),indent=2)+'\n');sys.exit(1 if rc else 3)
