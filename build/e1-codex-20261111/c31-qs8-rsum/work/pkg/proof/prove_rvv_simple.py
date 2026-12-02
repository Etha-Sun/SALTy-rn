#!/usr/bin/env python3
"""Compile independent candidate proofs; this development stage never certifies a kernel."""
import argparse,concurrent.futures,json,re,resource,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=8);a.add_argument('--run-dir',required=True);a.add_argument('--support',required=True);a.add_argument('--unit',required=True);a.add_argument('--strategy',required=True);a.add_argument('--vlen',required=True,type=int);a.add_argument('--retry-from');args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);S=Path(args.support).resolve();U=Path(args.unit).resolve();ST=Path(args.strategy).resolve()
NS='RsumRvv'+str(args.vlen)
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']+['-Q',str(S/'neon'),'NeonLib','-Q',str(S/'rvv'),'VektoRvv','-Q',str(S/'spec'),'Qs8Rsum','-Q',str(ST),'RsumStrategies','-Q',str(U),NS,'-Q',str(U/'qcp'),NS,'-Q',str(D),'RsumCandidates']
s=(U/'qcp/flat_goal.v').read_text();pre=s[:s.index('(*----- Function')]+'''
Local Opaque CharArray.full UCharArray.full UIntArray.full UShortArray.full rs_rwide rs_rnarrow rs_prefix rv_vwadd16_tu_list rv_vwadd_wv_i32_list rv_vle_s8_list rv_vget_list rv_vadd_vv_u32_list rv_vmv_v_x_u32_list rv_vmv_v_x_u16_list rv_vredsum_val rv_vmv_x_s_s32.
'''
names=re.findall(r'^Axiom proof_of_(\w+) :',s,re.M)
if args.retry_from:
 names=json.loads(Path(args.retry_from).read_text())['unresolved']
records=[]
def one(name):
 p=D/(name+'.v')
 expand=name+(', '+name+'_aux' if 'Definition '+name+'_aux' in s else '')
 proof=f'''Lemma proof_of_{name} : {name}.
Proof.
  unfold {expand}.
  intros; poly_store_unfold; Rename pre_process_pure; unfold UndefStructPredvint8m2_t, UndefStructPredvint16m4_t, UndefStructPredvint32m1_t, UndefStructPredvint32m2_t, UndefStructPredvint32m4_t, UndefStructPredvint32m8_t, rs_c004 in *;
  repeat match goal with H: _ /\\ _ |- _ => destruct H end;
  repeat match goal with
  | H: ?x = Z.pos ?c |- _ => is_var x; subst x
  | H: ?x = Z.neg ?c |- _ => is_var x; subst x
  | H: ?x = Z0 |- _ => is_var x; subst x
  end;
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
  rewrite ?local_field_address;
  repeat rewrite Z.quot_1_r in *;
  repeat match goal with |- ?lhs |-- ?rhs =>
    match rhs with
    | context[UShortArray.undef_full ?p ?n] => match lhs with context[UShortArray.full p n ?v] => fsep_apply(UShortArray.full_to_undef_full p n v) end
    | context[UIntArray.undef_full ?p ?n] => match lhs with context[UIntArray.full p n ?v] => fsep_apply(UIntArray.full_to_undef_full p n v) end
    | context[UCharArray.undef_full ?p ?n] => match lhs with context[UCharArray.full p n ?v] => fsep_apply(UCharArray.full_to_undef_full p n v) end
    end
  end;
  repeat lazymatch goal with
  | |- _ |-- “ _ ” && _ => apply coq_prop_andp_right;[|solve[assumption|reflexivity|repeat split;lia]]
  end;
  try(apply dump_spatial_left;solve[assumption|reflexivity|repeat split;lia]);
  try solve[apply derivable1_refl]; sepcon_assoc_change; cancel; try lia.
Qed.
Print Assumptions proof_of_{name}.
'''
 p.write_text(pre+'From Qs8Rsum Require Import FastSep.\nFrom '+NS+' Require Import flat_goal.\n'+proof)
 cmd=['timeout','300','prlimit','--as=34359738368','--',str(R/'.local/qcp/env-exec.sh'),*flags,str(p)];t=time.monotonic()
 r=subprocess.run(cmd,capture_output=True,text=True);p.with_suffix('.log').write_text(r.stdout+r.stderr)
 item=dict(name=name,command=cmd,rc=r.returncode,seconds=time.monotonic()-t);return item
with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
 for item in pool.map(one,names):
  records.append(item);print(item['name'],item['rc'],flush=True)
passed=[x['name']for x in records if x['rc']==0];failed=[x['name']for x in records if x['rc']!=0]
(D/'status.json').write_text(json.dumps(dict(command=[sys.executable,*sys.argv],records=records,proved=passed,unresolved=failed,partial=True,whole_kernel_verified=False,rc=3,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss),indent=2)+'\n');sys.exit(3)
