#!/usr/bin/env python3
import argparse,json,re,subprocess,time,concurrent.futures as cf
from pathlib import Path
P=Path(__file__).resolve().parents[1]
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--support',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32;D=Path(args.proof_dir).resolve();S=json.load(open(D/'status.json'));prefix=S['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');old=next(x for x in prefix if x.endswith('/support-state-04'));prefix=[x.replace(old,str(Path(args.support).resolve()))for x in prefix]
head='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts KernelVectorFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
'''
pr='''unfold test_rvv_entail_wit_5;left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
prop_apply (rd_mem_range M0). Intros_p HB.
replace (i_ptr-i_ptr) with 0 in * by lia.
rewrite (sublist_self (rd_read M0 i_ptr vl) vl ltac:(rewrite rd_read_length by lia;reflexivity)) in *.
assert(Addr:i_ptr=input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels))by lia.
rewrite Addr in *.
assert(HW:rd_window M0 (input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels)) vl)by assumption.
rewrite(e1_v16_read_step M0 input_pre input_stride_pre (channels_pre-channels) (rows_pre-r) (batch_size-current_batch) vl TN_2 T ltac:(lia) ltac:(lia) ltac:(intros j Hj;apply HB;apply HW;assumption)) in *.
rexists T_2. rexists TW_2.
assert(Hnext:rd_window M0 (input_pre+(((rows_pre-r)+(batch_size-current_batch))+1)*input_stride_pre+(channels_pre-channels)) vl).
{ apply (e1_inputs_window M0 input_pre rows_pre channels_pre input_stride_pre (((rows_pre-r)+(batch_size-current_batch))+1) (channels_pre-channels) vl);try assumption;lia. }
replace ((input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels))+input_stride_pre*1) with (input_pre+(((rows_pre-r)+(batch_size-current_batch))+1)*input_stride_pre+(channels_pre-channels)) in * by ring.
rewrite !logic_equiv_andp_assoc.
repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]).
repeat match goal with |- ?lhs |-- ?rhs => match rhs with context[UCharArray.undef_full ?p ?n] => match lhs with context[UCharArray.full p n ?L] => sep_apply(UCharArray.full_to_undef_full p n L) end end end.
repeat match goal with |- ?lhs |-- ?rhs => match rhs with context[UShortArray.undef_full ?p ?n] => match lhs with context[UShortArray.full p n ?L] => sep_apply(UShortArray.full_to_undef_full p n L) end end end.
sepcon_assoc_change;cancel.
'''
files=[]
for step in range(1,17):
 if args.only and str(step) not in args.only.split(','):continue
 code=pr.replace('test_rvv_entail_wit_5',f'test_rvv_entail_wit_{step+4}')
 if step>1:
  code=code.replace('(batch_size-current_batch)',f'((batch_size-current_batch)+{step-1})')
  point='rexists T_2. rexists TW_2.'
  code=code.replace(point,f'replace (((batch_size-current_batch)+{step-1})+1) with ((batch_size-current_batch)+{step}) in * by lia.\n'+point)
 if step==16:
  begin=code.index('assert(Hnext:');end=code.index('replace ((input_pre',begin);code=code[:begin]+code[end:]
 f=f'semantic_step_{step:02}.v';files.append(f)
 (D/f).write_text(head+f'Lemma proof_of_test_rvv_entail_wit_{step+4} : test_rvv_entail_wit_{step+4}.\nProof. '+code+f'Qed.\nPrint Assumptions proof_of_test_rvv_entail_wit_{step+4}.\n')
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'step-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
