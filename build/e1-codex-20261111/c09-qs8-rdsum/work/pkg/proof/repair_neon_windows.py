#!/usr/bin/env python3
import argparse,json,subprocess,time,concurrent.futures as cf
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();base=json.load(open(D/'status.json'));prefix=base['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s')
header='''From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
Require Import KernelFacts KernelMemoryFacts NeonMemoryFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem e1_v16 e1_v32 e1_prefix e1_inputs e1_zero IntArray.full UIntArray.full UShortArray.full.
'''
files=[]
for number,width in [(10,16),(22,8)]:
 if args.only and str(number)not in args.only.split(','):continue
 g=f'test_neon_entail_wit_{number}';f=f'windows_{number}.v';files.append(f)
 pr=f'''unfold {g};left;intros.
cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *.
rewrite ?local_field_address.
prop_apply(e1_mem_addresses M0). Intros_p HA.
replace input with(input_pre+(channels_pre-channels))in * by lia.
assert(ZW:{width}<=Z.max 8(Z.min 32 channels_pre)).
'''
 pr+=('{ apply Z.le_trans with(Z.min 32 channels_pre);[apply Z.min_glb;lia|apply Z.le_max_r]. }\n'if width==16 else'{ apply Z.le_max_l. }\n')
 expected='(e1_u64(input_pre+(channels_pre-channels)+(rows_pre-r+(e1_min252 r-current_batch)+0)*input_stride_pre))'
 pr+='pose proof PreH22 as Progress. rewrite Z.rem_mod_nonneg in Progress by lia.\npose proof PreH25 as Step. rewrite Z.rem_mod_nonneg in Step by lia.\n'
 pr+=f'''assert(S0:e1_selected current_batch 0 ip0 {expected} zero_pre).
{{ unfold e1_selected;left;split;[lia|].
 pose proof PreH26 as HG;unfold e1_inner_gate in HG;destruct HG as[[Hdead HC]|E];[lia|exact E]. }}
'''
 for j in range(7):
  pr+=f'''pose proof(e1_selected_row M0 input_pre rows_pre channels_pre input_stride_pre(channels_pre-channels)r current_batch {j} ip{j} zero_pre {width}
 HA ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia)
 ltac:(assumption) ltac:(assumption) ltac:(lia) ltac:(lia) ltac:(lia) ZW ltac:(assumption))as W{j}.
destruct W{j} as[HW{j} _].
'''
 pr+='andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia]]). sepcon_assoc_change;cancel;entailer!.'
 (D/f).write_text(header+f'Lemma proof_of_{g} : {g}.\nProof. '+pr+f'\nQed.\nPrint Assumptions proof_of_{g}.\n')
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'windows-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
