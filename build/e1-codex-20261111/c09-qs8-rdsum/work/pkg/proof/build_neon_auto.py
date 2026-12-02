#!/usr/bin/env python3
"""Compile fixed automatic scripts for actual generated NEON fields; no full-kernel success code."""
import argparse,concurrent.futures as cf,json,re,subprocess,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();base=json.load(open(D/'status.json'));assert base['base_passed'];prefix=base['records'][0]['command'][:-1];prefix[1]='120';prefix.insert(1,'--kill-after=5s')
names=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(D/'flat_goal.v').read_text(),re.M)
header='''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibLengths NeonLibV16Facts.
Require Import NeonControlFacts NeonMemoryFacts NeonKernelFacts NeonGroupFacts NeonWindowFacts NeonOutputFacts NeonTailFacts NeonChainFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
'''
files=[]
for i,(name,g)in enumerate(names):
 f=f'auto_{i:04}.v'
 if args.only and f[5:9]not in args.only.split(','):continue
 (D/f).write_text(header+f'Lemma {name} : {g}.\nProof. unfold {g}; intros; pre_process; entailer_with ltac:(lia). Qed.\nPrint Assumptions {name}.\n');files.append(f)
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
st=dict(jobs=args.jobs,base_passed=True,partial=True,whole_kernel_verified=False,records=base['records'][:2]+records,total_fields=len(names))
(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');raise SystemExit(3)
