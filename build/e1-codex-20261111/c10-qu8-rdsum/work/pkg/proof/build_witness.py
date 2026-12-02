#!/usr/bin/env python3
"""Extract the actual public entry Require from its first C-body call obligation and construct a concrete heap."""
import argparse,hashlib,json,shutil,subprocess,time
from pathlib import Path
from paths import PKG as P, REPO as R
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,default=128);a.add_argument('--jobs',type=int,default=32);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);U=Path(args.unit).resolve();S=Path(args.support).resolve();src=U/'bridge_goal.v';goal=src.read_text();start=goal.index('Definition equivalent_partial_solve_wit_1_aux');body=goal[start:goal.index('|--',start)];pos=body.index('forall')+len('forall');bind=[]
while True:
 while body[pos].isspace():pos+=1
 if body[pos]!='(':break
 begin=pos;depth=0
 while True:
  depth+=(body[pos]=='(')-(body[pos]==')');pos+=1
  if not depth:break
 bind.append(body[begin+1:pos-1])
variables=[b.split(':',1)for b in bind if not b.startswith('PreH')];pure=[b.split(':',1)[1].strip()for b in bind if b.startswith('PreH')];spatial=[l.strip().lstrip('*').strip()for l in body[pos:].splitlines()];spatial=[l for l in spatial if l.startswith('(')and not l.startswith('((( &(')];assert len(pure)==12 and len(spatial)==3
statement='Definition equivalent_pre_satisfiable : Prop :=\n exists '+ ' '.join('('+n.strip()+':'+t.strip()+')'for n,t in variables)+' (s:model),\n '+' /\\ '.join(pure)+' /\\ ('+' ** '.join(spatial)+') s.\n'
header=goal[:goal.index('(*----- Function')];(D/'Witness.v').write_text(header+'From SimpleC.SL Require Import CommonAssertion ConAssertion.\nFrom RdsumWitness Require Import HeapHelpers.\n'+statement+(P/'proof/witness/NonEmpty.v').read_text().replace('(fun a=>Z.min a 32)',f'(fun a=>Z.min a {args.vlen//4})'));shutil.copy2(P/'proof/witness/HeapHelpers.v',D/'HeapHelpers.v');records=[]
flags=json.load(open(R/'.local/qcp/runtime/coq-flags.json'))['flags']+['-Q',str(S/'Core'),'Qu8Rdsum','-Q',str(S/'Rvv'),'VektoRvv','-Q',str(S/'NeonLib'),'NeonLib','-Q',str(S/'Layout'),'LayoutNeon','-Q',str(S/'NeonCore'),'NeonCore','-Q',str(D),'RdsumWitness'];rc=0
for f in ('HeapHelpers.v','Witness.v'):
 cmd=['timeout','--kill-after=5s','300','prlimit','--as=17179869184','--',str(R/'.local/qcp/env-exec.sh'),*flags,f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);records.append(dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t));print(f,r.returncode,flush=True)
 if r.returncode:rc=r.returncode;break
(D/'status.json').write_text(json.dumps(dict(jobs=args.jobs,rc=rc,partial=rc!=0,scope='actual public precondition nonemptiness witness',passed=rc==0,source_goal=str(src),source_goal_sha256=hashlib.sha256(src.read_bytes()).hexdigest(),whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(rc)
