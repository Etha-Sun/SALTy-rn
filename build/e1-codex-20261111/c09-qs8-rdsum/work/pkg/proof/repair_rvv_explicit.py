#!/usr/bin/env python3
"""Emit explicit array-length exports from each original auxiliary LHS; preserve every original VC."""
import argparse,concurrent.futures as cf,json,re,subprocess,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--only');args=a.parse_args();assert args.jobs==32;D=Path(args.proof_dir).resolve();S=json.loads((D/'status.json').read_text());prefix=S['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s');goal=(D/'flat_goal.v').read_text();records=[];files=[]
pre=(D/'length_auto_044.v').read_text();pre='Ltac gen_lists := repeat (match goal with |- ?lhs |-- _ => match lhs with\n'+''.join(' | context['+A+'Array.full _ _ ?l] => assert_fails(is_var l); let v:=fresh "contents" in generalize l;intro v\n' for A in ['UInt','UShort','UChar','Int','Char'])+' end end).\n'
def args3(s):
 out=[];i=0
 while len(out)<3:
  while i<len(s) and s[i].isspace():i+=1
  st=i;depth=0;quote=False
  while i<len(s):
   c=s[i]
   if c=='"':quote=not quote
   if not quote:
    if c=='(':depth+=1
    elif c==')':
     if depth==0:break
     depth-=1
    elif c.isspace() and depth==0:break
   i+=1
  out.append(s[st:i])
 return out
for r in S['records']:
 if not r['file'].startswith('auto_') or r['rc']==0:continue
 if args.only and r['file'][5:8] not in args.only.split(','):continue
 src=(D/r['file']).read_text();name,g=re.search(r'Lemma (\w+) : (\w+)\.',src).groups()
 if '_partial_solve_' not in g or g.endswith('_pure'):continue
 aux=g+'_aux';m=re.search(r'^Definition '+aux+r' :=(.*?)(?=^Definition |\Z)',goal,re.S|re.M)
 if not m:continue
 lhs=m.group(1).split('|--',1)[0];arr=[]
 for l in lhs.splitlines():
  z=re.search(r'\b(Int|UInt|UShort|UChar|Char)Array\.full\s+(.*)',l)
  if z:
   p,n,_=args3(z[2]);item=(z[1],p,n)
   if item not in arr:arr.append(item)
 f='restore7_'+r['file'];files.append(f)
 head=src[:src.index('Lemma ')].replace('From Coq Require Import ZArith List Lia.','From Coq Require Import ZArith List Lia String.\nLocal Open Scope string_scope.')+'From RdsumRvv128 Require Import KernelFacts.\nLocal Opaque VektoRvv.RvvModel.rv_vwadd_wv_i16_list VektoRvv.RvvModel.rv_vwadd_wv_i32_list VektoRvv.RvvModel.rv_vle_s8_list VektoRvv.RvvModel.vgen e1_v16 e1_v32 e1_prefix rd_mem rd_rest rd_read.\n'+pre
 pr=f'unfold {g}; intros _; unfold {aux}; intros; unfold Types.UndefStructPredvint8m2_t, Types.UndefStructPredvint16m4_t, Types.UndefStructPredvint32m8_t in *.\n'
 closed=[]
 for line in lhs.splitlines():
  mm=re.search(r'\brd_rest\s+(.*)',line)
  if mm:
   _,p,n=args3(mm[1]);closed.append((p,n));pr+=f'let pointer_term:=constr:({p}) in let length_term:=constr:({n}) in lazymatch goal with |- context[rd_rest ?mem pointer_term length_term] => sep_apply (rd_read_close mem pointer_term length_term) end.\n'
 arr=[(A,p,n) for A,p,n in arr if not(A=='Char' and (p,n)in closed)]
 rhs=m.group(1).split('|--',1)[1]
 if 'rd_mem M ' in lhs:
  for line in rhs.splitlines():
   mm=re.search(r'\bCharArray.full\s+(.*)',line)
   if mm:
    p,n,_=args3(mm[1]);pr+=f'let pointer_term:=constr:({p}) in let length_term:=constr:({n}) in lazymatch goal with |- context[rd_mem ?mem] => sep_apply (rd_read_open mem pointer_term length_term ltac:(lia) ltac:(assumption)) end.\n'
 pr+='gen_lists.\n'
 for i,(A,p,n) in enumerate(arr):
  pr+=f'let pointer_term:=constr:({p}) in let length_term:=constr:({n}) in match goal with |- context[{A}Array.full pointer_term length_term ?values] => prop_apply ({A}Array.full_Zlength pointer_term length_term values); Intros_p length_{i} end.\n'
 pr+='repeat match goal with |- context[sublist ?a ?a ?L] => rewrite (Zsublist_nil L a a ltac:(lia)) end.\n'

 pr+='cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; rewrite ?local_field_address; replace (32-32) with 0 in * by lia; rewrite ?UCharArray.full_empty, ?UShortArray.full_empty.\n'
 for A in ('UChar','UShort','UInt','Int'):
  pr+=f'repeat match goal with |- ?lhs |-- ?rhs => match rhs with context[{A}Array.undef_full ?p ?n] => match lhs with context[{A}Array.full p n ?L] => sep_apply ({A}Array.full_to_undef_full p n L) end end end.\n'
 pr+='entailer_with ltac:(lia).'
 (D/f).write_text(head+f'Lemma {name} : {g}.\nProof. {pr} Qed.\nPrint Assumptions {name}.\n')
def run(f):
 cmd=[*prefix,f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(Path(f).stem+'.log')).write_text(r.stdout+r.stderr);records.append(dict(file=f,command=cmd,rc=r.returncode,seconds=time.monotonic()-t));print(f,r.returncode,flush=True)
with cf.ThreadPoolExecutor(max_workers=args.jobs) as ex:list(ex.map(run,files))
(D/'restore7-status.json').write_text(json.dumps(dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,records=records),indent=2)+'\n');raise SystemExit(3)
