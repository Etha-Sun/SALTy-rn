#!/usr/bin/env python3
"""Fresh hardware/model comparisons for every provider used by c29."""
import argparse,hashlib,json,os,subprocess,time,resource
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
PKG=Path(__file__).resolve().parents[1]
ZL=lambda xs:'['+';'.join(map(str,xs))+']'
S8=lambda x:x if x<128 else x-256
PRE='''From Coq Require Import ZArith List Bool.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Fixpoint eqs (a b:list Z) : bool := match a,b with
 | nil,nil => true | x::xs,y::ys => (x =? y) && eqs xs ys | _,_ => false end.
'''
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--repo',required=True,type=Path);ap.add_argument('--run-dir',required=True,type=Path);ap.add_argument('--models',required=True,type=Path);ap.add_argument('--lowered-rvv',required=True,type=Path);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args()
 repo=a.repo.resolve();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
 if any(rd.iterdir()):raise RuntimeError('Expected empty run directory')
 lib=repo/'build/e2e3-workers-20261106/intrinsics-v1.7.4';tools=repo/'research/sol-pipeline-comparison-20261030/tools';zig=tools/'ziglang/zig';env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
 flags=json.loads((repo/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=['-Q',a.models.resolve()/'NeonLib','NeonLib','-Q',a.models.resolve()/'VektoRvv','VektoRvv']
 records=[];groups={}
 def run(label,cmd,expected=0):
  cmd=['timeout','600','prlimit','--as='+str(32*2**30),'--',*map(str,cmd)];t=time.monotonic()
  with (rd/(label+'.out')).open('w') as out,(rd/(label+'.err')).open('w') as err:r=subprocess.run(cmd,stdout=out,stderr=err,env=env)
  records.append(dict(label=label,argv=cmd,rc=r.returncode,seconds=time.monotonic()-t,children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
  if expected==0 and r.returncode:raise RuntimeError(label)
  return r.returncode
 status=dict(passed=False,command_line=__import__('sys').argv,records=records,groups=groups)
 def add(group,expr,expected,boolean=False):groups.setdefault(group,[]).append((expr,expected,boolean))
 try:
  run('build-neon',[zig,'cc','-target','aarch64-linux-musl','-O2','-static','-ffp-contract=off','-DNEON_LIBRARY_DT="'+str(lib/'neon/difftest/neon_dt.c')+'"',PKG/'difftest/neon_intrinsics.c','-o',rd/'neon'])
  run('native-neon',[tools/'qemu-aarch64-static',rd/'neon'])
  binary={'vmaxq_s8':16,'vminq_s8':16,'vmax_s8':8,'vmin_s8':8}
  unary={'vget_low_s8':16,'vreinterpret_u16_s8':8,'vreinterpret_u32_s8':8}
  store_sizes={'vst1q_s8':16,'vst1_s8':8,'vst1_lane_s8':1,'vst1_lane_u16_sb':2,'vst1_lane_u32_sb':4}
  for line in (rd/'native-neon.out').read_text().splitlines():
   left,right=line.split('|');t=left.split();op=t[0];imm=int(t[1]);xs=list(map(int,t[2:]));out=list(map(int,right.split()));f='NeonLib.n_'+op
   if op in binary:
    n=binary[op];expr=f+' '+ZL(xs[:n])+' '+ZL(xs[n:])
   elif op in unary:expr=f+' '+ZL(xs)
   elif op=='vdupq_n_s8':expr=f+' ('+str(S8(xs[0]))+')'
   elif op=='vext_s8':expr=f+' '+ZL(xs[:8])+' '+ZL(xs[8:])+' '+str(imm)
   elif op in ('vld1q_s8','vld1_s8'):
    off=xs[0];n=16 if op=='vld1q_s8' else 8;expr=f+' '+ZL([S8(v) for v in xs[1+off:1+off+n]])
   elif op in store_sizes:
    off=xs[0];size=store_sizes[op];expr=f+' '+ZL(xs[1:])+((' '+str(imm)) if 'lane' in op else '')
    assert all(x==85 for i,x in enumerate(out) if not off<=i<off+size)
    out=[S8(x) for x in out[off:off+size]]
   else:raise RuntimeError('Uncovered '+op)
   add('neon_'+op,expr,ZL(out))
  run('build-rvv',[zig,'cc','-target','riscv64-linux-musl','-mcpu=baseline_rv64+v','-O2','-static','-ffp-contract=off','-I'+str(a.lowered_rvv.resolve()),PKG/'difftest/rvv_intrinsics.c','-o',rd/'rvv'])
  assert '#include "qcp_rvv_ptr_ops.h"' in (PKG/'difftest/rvv_intrinsics.c').read_text()
  assert 'qcp_p_copy_vint8m8_t(&y,&x)' in (PKG/'difftest/rvv_intrinsics.c').read_text()
  for vl in (128,256,512):
   run('native-rvv'+str(vl),[tools/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={vl},vext_spec=v1.0',rd/'rvv'])
   for line in (rd/('native-rvv'+str(vl)+'.out')).read_text().splitlines():
    if line.startswith('setvl '):
     _,avl,v=line.split();add(f'rvv{vl}_setvl',f'vsetvl_relb {vl} {avl} {v}','true',True);continue
    left,right=line.split('|');t=left.split();op=t[0];n=int(t[1]);scalar=int(t[2]);xs=list(map(int,t[3:]));out=list(map(int,right.split()))
    assert len(xs)==vl and len(out)==n
    expr={'load':f'rv_vle_s8_list {n} '+ZL([S8(x) for x in xs]),'max':f'rv_vmax_s8_list {n} '+ZL(xs)+f' ({scalar})','min':f'rv_vmin_s8_list {n} '+ZL(xs)+f' ({scalar})','store':f'rv_vse_s8_list {n} '+ZL(xs),'copy':ZL(xs)}[op]
    add(f'rvv{vl}_{op}',expr,ZL([S8(x) for x in out] if op=='store' else out))
  def check_group(item):
   name,rows=item;p=rd/(name+'.v');checks=[f'({e})' if b else f'(eqs ({e}) ({o}))' for e,o,b in rows]
   p.write_text(PRE+'\nExample checks : forallb (fun x=>x) '+ZL(checks)+' = true.\nProof. vm_compute. reflexivity. Qed.\n')
   run(name,[repo/'.local/qcp/env-exec.sh',*flags,*base,p])
   e,o,b=rows[0];bad=rd/(name+'_negative.v')
   term=f'vsetvl_relb {name.split("_")[0][3:]} 1 0' if b else f'eqs ({e}) (match {o} with nil=>[1] | x::xs=>Z.lxor x 1::xs end)'
   bad.write_text(PRE+'\nExample rejects_mutant : '+term+' = true.\nProof. vm_compute. reflexivity. Qed.\n')
   rc=run(name+'_negative',[repo/'.local/qcp/env-exec.sh',*flags,*base,bad],expected=1)
   assert rc!=0 and ('Unable to unify' in (rd/(name+'_negative.err')).read_text() or 'Unable to unify' in (rd/(name+'_negative.out')).read_text())
   return name,len(rows)
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:counts=dict(pool.map(check_group,groups.items()))
  status['groups']=counts;status['passed']=True
 finally:
  if not status['passed']:status['groups']={n:len(rows) for n,rows in groups.items()}
  (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 print(json.dumps(status['groups'],indent=2))
if __name__=='__main__':main()
