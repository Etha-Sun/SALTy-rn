#!/usr/bin/env python3
"""Prove remaining actual fields using bounded scalar casts and arithmetic."""
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--prefix',default='arith_');a.add_argument('--status-name',default='arithmetic-status.json');a.add_argument('--only-fields');args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();base=json.load(open(D/'status.json'));prefix=base['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');goal=(D/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',goal,re.M)
proven=set()
for sn in ('seed-status.json','remap-status.json','arithmetic-status.json','arithmetic2-status.json'):
 if not (D/sn).exists():continue
 for r in json.load(open(D/sn))['records']:
  if r['rc']==0:proven.update(re.findall(r'Lemma (proof_of_\w+)\s*:',(D/r['file']).read_text()))
head='''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib NeonLibLengths NeonLibV16Facts.
Require Import NeonControlFacts NeonMemoryFacts NeonKernelFacts NeonGroupFacts NeonWindowFacts NeonOutputFacts NeonTailFacts NeonChainFacts NeonR53Facts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
Ltac scalar_casts :=
 repeat match goal with
 | |- context[signed_last_nbits ?x 32] =>
   let E:=fresh "Cast" in
   assert(E:signed_last_nbits x 32=x)by
    (apply signed_last_nbits_eq;[lia|change(-2147483648<=x<2147483648);lia]);
   rewrite E in *;clear E
 | |- context[unsigned_last_nbits ?x 64] =>
   let E:=fresh "Cast" in
   assert(E:unsigned_last_nbits x 64=x)by
    (apply unsigned_last_nbits_eq;change(0<=x<18446744073709551616);lia);
   rewrite E in *;clear E
 end.
'''
files=[];owners={};only=set(json.load(open(args.only_fields))) if args.only_fields else None
for i,(name,g) in enumerate(fields):
 if name in proven or (only is not None and name not in only):continue
 f=f'{args.prefix}{i:04}.v';files.append(f);owners[f]=name
 code=head+f'''Lemma {name} : {g}.
Proof. unfold {g};intros;pre_process;
try (pose proof(neon_r53_quotient rows_pre ltac:(lia))as Q53);
try (rewrite (neon_r53_signed_rows rows_pre ltac:(lia))in *);
try (rewrite (neon_r53_signed_batches rows_pre ltac:(lia))in *);
try (rewrite <- (neon_r53_ceil rows_pre ltac:(lia))in *);
try (pose proof(e1_min252_bounds r ltac:(lia))as Cap53);
scalar_casts;
entailer_with ltac:(scalar_casts;lia).
Qed.
Print Assumptions {name}.
'''
 (D/f).write_text(code)
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,field=owners[f],command=cmd,rc=r.returncode,seconds=time.monotonic()-t,sha256=hashlib.sha256((D/f).read_bytes()).hexdigest())
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/args.status_name).write_text(json.dumps(dict(jobs=args.jobs,records=records,partial=True,whole_kernel_verified=False),indent=2)+'\n');raise SystemExit(3)
