#!/usr/bin/env python3
"""Prove concrete auxiliary frames without unfolding intrinsic list functions."""
import argparse,json,re,subprocess,time,concurrent.futures as cf
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');a.add_argument('--prefix',default='resource_');args=a.parse_args();assert args.jobs==32;D=Path(args.proof_dir).resolve();S=json.load(open(D/'status.json'));prefix=S['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');goal=(D/'flat_goal.v').read_text()
def args3(s):
 out=[];i=0
 while len(out)<3:
  while i<len(s)and s[i].isspace():i+=1
  st=i;depth=0;quote=False
  while i<len(s):
   c=s[i]
   if c=='"':quote=not quote
   if not quote:
    if c=='(':depth+=1
    elif c==')':
     if not depth:break
     depth-=1
    elif c.isspace()and not depth:break
   i+=1
  out.append(s[st:i])
 return out
head='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Rdsum Require Import NeonState.
From NeonLib Require Import NeonLib.
Require Import KernelFacts KernelMemoryFacts NeonKernelFacts NeonControlFacts.
From RdsumNeon Require Import flat_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope. Local Open Scope Z_scope. Local Open Scope sac.
Local Opaque rd_mem rd_read rd_rest e1_v16 e1_v32 e1_prefix n_vdupq_n_s32 n_vmovq_n_s16 n_vld1_s8 n_vaddw_s8 n_vget_low_s16 n_vget_high_s16 n_vaddw_s16 n_vld1q_s32 n_vaddq_s32 n_vst1q_s32 n_vld1_s32 n_vadd_s32 n_vget_low_s32 n_vst1_s32 n_vextq_s32 n_vgetq_lane_s32 UIntArray.full IntArray.full UShortArray.full UCharArray.full CharArray.full.
'''
proven=set()
for source in D.glob('*.v'):
 vo=source.with_suffix('.vo')
 if not vo.exists()or vo.stat().st_mtime_ns<source.stat().st_mtime_ns:continue
 code=source.read_text()
 if re.search(r'\b(Abort|Admitted|admit|Axiom|Parameter)\b',code):continue
 proven.update(re.findall(r'Lemma (proof_of_\w+)\s*:',code))
files=[]
AR=json.load(open(D/'arithmetic-status.json'))
for r in sorted(AR['records'],key=lambda x:x['file']):
 f=r['file']
 if not f.startswith('arith_')or not r['rc']:continue
 if args.only and f[5:].split('.')[0]not in args.only.split(','):continue
 src=(D/f).read_text();name,g=re.search(r'Lemma (\w+) : (\w+)',src).groups();aux=g+'_aux'
 if name in proven:continue
 if '_partial_solve_'not in g or g.endswith('_pure'):continue
 m=re.search(r'^Definition '+aux+r' :=(.*?)(?=^Definition |\Z)',goal,re.S|re.M)
 if m:begin=f'unfold {g};intros _;unfold {aux};intros.'
 else:
  m=re.search(r'^Definition '+g+r' :=(.*?)(?=^Definition |\Z)',goal,re.S|re.M)
  if not m:continue
  begin=f'unfold {g};intros.'
 lhs,rhs=m[1].split('|--',1);arr=[];closed=[]
 pr=begin+f'\nunfold Types.UndefStructPredint8x8_t, Types.UndefStructPredint16x8_t, Types.UndefStructPredint16x4_t, Types.UndefStructPredint32x4_t, Types.UndefStructPredint32x2_t in *.\ncbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;rewrite ?local_field_address. repeat match goal with |- context[?x-?x]=>replace(x-x)with 0 in * by lia end. cbn [Z.quot Z.div Z.modulo] in *. sepcon_assoc_change.\n'
 for line in lhs.splitlines():
  mm=re.search(r'\brd_rest\s+(.*)',line)
  if mm:
   _,p,n=args3(mm[1]);closed.append((p,n));pr+=f'let p:=constr:({p}) in let n:=constr:({n}) in lazymatch goal with |- context[rd_rest ?mem p n]=>sep_apply(rd_read_close mem p n)end.\n'
 for line in lhs.splitlines():
  mm=re.search(r'\b(Int|UInt|UShort|UChar|Char)Array.full\s+(.*)',line)
  if mm:
   p,n,_=args3(mm[2]);item=mm[1],p,n
   if item not in arr and not(mm[1]=='Char'and(p,n)in closed):arr.append(item)
 for i,(A,p,n)in enumerate(arr):
  pr+=f'let p:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ({p}) in let n:=eval cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in ({n}) in match goal with |- context[{A}Array.full p n ?values]=>lazymatch goal with H:Zlength values=n |- _=>idtac | H:n=Zlength values |- _=>idtac | |- context[Zlength values]=>prop_apply({A}Array.full_Zlength p n values);Intros_p length_{i} | _=>idtac end end.\n'
 for line in rhs.splitlines():
  mm=re.search(r'\bCharArray.full\s+(.*)',line)
  if mm:
   p,n,_=args3(mm[1]);pr+=f'let p:=constr:({p}) in let n:=constr:({n}) in lazymatch goal with |- context[rd_mem ?mem]=>sep_apply(rd_read_open mem p n ltac:(lia) ltac:(assumption))end.\n'
 for A in ('Int','UInt','UShort','UChar','Char'):
  pr+=f'repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[{A}Array.undef_full ?p ?m]=>match lhs with context[{A}Array.full p ?n ?L]=>assert_fails(unify m n);sep_apply({A}Array.full_split_to_full p m n L ltac:(lia))end end end.\n'
 pr+='repeat match goal with |- context[sublist ?a ?a ?L]=>rewrite(Zsublist_nil L a a ltac:(lia))end.\n'
 pr+='andp_assoc_change. repeat(eapply coq_prop_andp_right;[|first[reflexivity|assumption|lia|solve[rewrite Zlength_sublist by lia;lia]]]).\n'
 for A in ('UChar','UShort','UInt','Int'):
  pr+=f'repeat match goal with |- ?lhs |-- ?rhs=>match rhs with context[{A}Array.undef_full ?p ?n]=>match lhs with context[{A}Array.full p n ?L]=>sep_apply({A}Array.full_to_undef_full p n L)end end end.\n'
 pr+='cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size];rewrite ?sizeof_int, ?sizeof_char. rewrite ?IntArray.undef_full_empty, ?UIntArray.undef_full_empty, ?UShortArray.undef_full_empty, ?UCharArray.undef_full_empty.\n'
 for A in ('Int','UInt','UShort','UChar','Char'):
  pr+=f'repeat match goal with |- ?lhs |-- ?rhs=>match lhs with context[{A}Array.full ?p ?n ?L]=>match rhs with context[{A}Array.full ?q n L]=>assert_fails(unify p q);let E:=fresh in assert(E:{A}Array.full p n L={A}Array.full q n L)by(f_equal;lia);rewrite E end end end.\n'
 pr+='sepcon_assoc_change;cancel;entailer!.'
 f=args.prefix+f;old=D/f;vo=old.with_suffix('.vo')
 if vo.exists()and old.exists()and vo.stat().st_mtime_ns>=old.stat().st_mtime_ns:continue
 files.append(f);(D/f).write_text(head+f'Lemma {name} : {g}.\nProof. '+pr+f'\nQed.\nPrint Assumptions {name}.\n')
def run(f):
 c=prefix+[f];t=time.monotonic();r=subprocess.run(c,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,command=c,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,files))
(D/'resources-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
