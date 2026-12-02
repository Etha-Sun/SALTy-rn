#!/usr/bin/env python3
import argparse,concurrent.futures as cf,json,re,subprocess,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();st=json.load(open(D/'status.json'));prefix=st['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');text=(D/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_test_neon_entail_wit_\w+)\s*:\s*(\w+)\.',text,re.M)
head='''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import NeonInitFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque e1_v16 e1_v32 e1_prefix rd_mem.
'''
files=[]
for name,g in fields:
 b=re.search(r'^Definition '+g+r' :=(.*?)(?=^Definition |\Z)',text,re.S|re.M)[1];rhs=b.rsplit('|--',1)[1]
 if 'n_vmovq_n_s16'not in rhs or 'n_vaddw_s8'in rhs or 'e1_done'not in rhs:continue
 m=re.search(r'e1_inner_gate\s+r\s+(r|252)\s',rhs)
 if not m:continue
 cap=m[1];file='initial_'+g.removeprefix('test_neon_entail_wit_')+'.v';files.append(file)
 proof=f'''unfold {g};right;intros.
assert(Rpos:0<r)by lia.
assert(RV:0<=retval<=252)by lia.
assert(SRet:signed_last_nbits retval 32=retval).
{{ apply signed_last_nbits_eq;[lia|change(-2147483648<=retval<2147483648);lia]. }}
rewrite ?SRet.
assert(Cap:e1_min252 r={cap}).
{{ unfold e1_min252;apply Z.min_{'l'if cap=='r'else'r'};lia. }}
assert(Done:e1_done r {cap}=0).
{{ unfold e1_done;rewrite Cap,Z.sub_diag;apply Z.min_r;lia. }}
rewrite !Done,!neon_v16_zero,Cap.
repeat rewrite Z.sub_diag. repeat rewrite Z.add_0_r. repeat rewrite Z.add_0_l.
assert(Progress:Z.rem(rows_pre-r)252=0).
{{ match goal with H:e1_progress rows_pre r |- _=>
 pose proof H as HP;unfold e1_progress in HP;destruct HP as[E|HP];[lia|];
 rewrite Z.rem_mod_nonneg by lia;exact HP end. }}
repeat match goal with H:e1_ptr_gate r ?p ?q |- _=>
 let E:=fresh in assert(E:p=q)by(unfold e1_ptr_gate in H;destruct H;lia);clear H end.
unfold e1_inner_gate.
entailer_with ltac:(intuition lia).
'''
 (D/file).write_text(head+f'Lemma {name} : {g}.\nProof. '+proof+f'Qed.\nPrint Assumptions {name}.\n')
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'initial-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
