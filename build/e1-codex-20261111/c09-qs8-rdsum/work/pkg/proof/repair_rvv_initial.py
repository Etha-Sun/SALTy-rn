#!/usr/bin/env python3
import argparse,json,re,subprocess,concurrent.futures as cf,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();S=json.loads((D/'status.json').read_text());prefix=S['records'][0]['command'][:-1];prefix[1]='180'
proofs={19:'''unfold test_rvv_entail_wit_1; left; intros. unfold e1_C005 in *. rewrite Z.sub_diag, e1_prefix_zero. rewrite sublist_self by lia. rewrite ?IntArray.full_empty. entailer_with ltac:(lia).''',20:'''unfold test_rvv_entail_wit_2; left; intros. rexists T. replace (rows_pre-rows_pre) with 0 by lia. rewrite e1_v32_zero. rewrite !logic_equiv_andp_assoc. repeat (eapply coq_prop_andp_right; [|first [assumption|lia]]). sepcon_assoc_change; cancel.'''}
for i,g,which,zero in [(21,'test_rvv_entail_wit_3_1','l','r-r'),(22,'test_rvv_entail_wit_3_2','r','240-240')]:
 proofs[i]=f'unfold {g};left;intros. rexists T_2. rexists TW. cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *. replace ({zero}) with 0 in * by lia. rewrite e1_v16_zero. unfold e1_min240; rewrite Z.min_{which} by lia. rewrite !logic_equiv_andp_assoc. repeat(eapply coq_prop_andp_right;[|first[assumption|lia]]). sepcon_assoc_change;cancel.'
files=[]
for i,p in proofs.items():
 if args.only and str(i) not in args.only.split(','):continue
 src=(D/f'auto_{i:03}.v').read_text();name,g=re.search(r'Lemma (\w+) : (\w+)\.',src).groups();head=src[:src.index('Lemma ')]+ ('From RdsumRvv128 Require Import KernelFacts.\n' if (D/'KernelFacts.v').exists() else 'Require Import KernelFacts.\n')+'Local Opaque rd_mem IntArray.full UIntArray.full e1_prefix e1_inputs e1_zero.\n'
 f=f'initial_{i:03}.v';files.append(f);(D/f).write_text(head+f'Lemma {name} : {g}.\nProof. {p} Qed.\nPrint Assumptions {name}.\n')
def run(f):
 t=time.monotonic();cmd=prefix+[f];r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:records=list(ex.map(run,files))
(D/'initial-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n')
raise SystemExit(3)
