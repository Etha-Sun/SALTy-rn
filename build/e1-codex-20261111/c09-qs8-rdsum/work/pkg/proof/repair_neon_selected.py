#!/usr/bin/env python3
"""Check the actual pure selected-row obligations, using their full generated contexts."""
import argparse,concurrent.futures as cf,json,re,subprocess,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();st=json.load(open(D/'status.json'));prefix=st['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');text=(D/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_test_neon_entail_wit_\w+)\s*:\s*(\w+)\.',text,re.M)
header='''From Coq Require Import ZArith Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
'''
files=[]
for name,g in fields:
 body=re.search(r'^Definition '+g+r' :=(.*?)(?=^Definition |\Z)',text,re.S|re.M)[1];rhs=body.rsplit('|--',1)[1]
 if 'e1_selected'not in rhs or 'EX 'in rhs or 'rd_window'in rhs:continue
 if args.only and g.removeprefix('test_neon_entail_wit_')not in args.only.split(','):continue
 file='selected_'+g.removeprefix('test_neon_entail_wit_')+'.v';files.append(file)
 (D/file).write_text(header+f'''Lemma {name} : {g}.
Proof. unfold {g};right;intros.
assert(Pos:0<current_batch)by lia.
repeat match goal with H:e1_inner_gate ?rr current_batch ?p ?q |- _=>
 let E:=fresh in pose proof H as E;unfold e1_inner_gate in E;
 destruct E as[[Hrr Hdead]|E];[lia|];clear H end.
unfold e1_selected.
entailer_with ltac:(intuition lia).
Qed.
Print Assumptions {name}.
''')
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'selected-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
