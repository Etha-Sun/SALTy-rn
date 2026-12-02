#!/usr/bin/env python3
import argparse,json,re,subprocess,time,concurrent.futures as cf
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
for which in (1,2):
 g=f'test_rvv_entail_wit_4_{which}';f=f'windows_4_{which}.v';files.append(f)
 pr=f'''unfold {g};left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
rexists TN_2. rexists TW_3.
assert(Addr:i_ptr=input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels))by lia.
assert(Hwindows:forall j,0<=j<16 ->rd_window M0 (i_ptr+j*input_stride_pre) vl).
{{ intros j Hj;rewrite Addr.
replace (input_pre+((rows_pre-r)+(batch_size-current_batch))*input_stride_pre+(channels_pre-channels)+j*input_stride_pre) with (input_pre+(((rows_pre-r)+(batch_size-current_batch))+j)*input_stride_pre+(channels_pre-channels)) by ring.
apply (e1_inputs_window M0 input_pre rows_pre channels_pre input_stride_pre (((rows_pre-r)+(batch_size-current_batch))+j) (channels_pre-channels) vl);try assumption;lia. }}
'''
 total='input_stride_pre'
 for j in range(16):
  p='i_ptr' if not j else f'(i_ptr+({total}*1))'
  pr+=f'assert(HW{j}:rd_window M0 {p} vl). {{ replace {p} with (i_ptr+{j}*input_stride_pre) by ring;apply Hwindows;lia. }}\n'
  if j:total=f'({total}+input_stride_pre)'
 pr+='rewrite !logic_equiv_andp_assoc. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]). sepcon_assoc_change;cancel.'
 (D/f).write_text(head+f'Lemma proof_of_{g} : {g}.\nProof. '+pr+f'\nQed.\nPrint Assumptions proof_of_{g}.\n')
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'windows-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
