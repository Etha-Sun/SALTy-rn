#!/usr/bin/env python3
import argparse,json,subprocess,time,concurrent.futures as cf
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);args=a.parse_args();assert args.jobs==32;D=Path(args.proof_dir).resolve();S=json.load(open(D/'status.json'));prefix=S['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s')
head='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import RvvState.
Require Import KernelFacts KernelMemoryFacts.
From RdsumRvv128 Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix.
'''
files=[]
for tail,tn,tw,window in [('22_1','TN','TW_2',False),('22_2','TN_3','TW_4',False),('23_1','TN_3','TW_4',True),('23_2','TN_3','TW_4',True)]:
 g='test_rvv_entail_wit_'+tail;f='transition_'+tail+'.v';files.append(f);pr=f'unfold {g};left;intros. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. rexists {tn}. rexists {tw}.\n'
 if window:pr+='''assert(Addr:i_ptr=input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels))by lia.
assert(HW:rd_window M0 i_ptr vl).
{ rewrite Addr;apply(e1_inputs_window M0 input_pre rows_pre channels_pre input_stride_pre ((rows_pre-r)+(batch_size-current_batch)) (channels_pre-channels) vl);try assumption;lia. }
'''
 pr+='andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]). sepcon_assoc_change;cancel.\n'
 (D/f).write_text(head+f'Lemma proof_of_{g} : {g}.\nProof. '+pr+f'Qed.\nPrint Assumptions proof_of_{g}.\n')
def run(f):
 c=prefix+[f];t=time.monotonic();r=subprocess.run(c,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=c,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'transitions-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
