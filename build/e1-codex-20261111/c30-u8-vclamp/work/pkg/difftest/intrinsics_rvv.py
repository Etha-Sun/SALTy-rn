#!/usr/bin/env python3
import argparse,pathlib,subprocess,os,json,concurrent.futures,time,resource
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--coq-lib',type=pathlib.Path,required=True);p.add_argument('--lowered',type=pathlib.Path,required=True);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
root=a.repo.resolve();pkg=pathlib.Path(__file__).resolve().parents[1];out=a.run_dir.resolve();out.mkdir(parents=True,exist_ok=False);tools=root/'research/sol-pipeline-comparison-20261030/tools';commands=[]
env=dict(os.environ,VEKTO_REPO_ROOT=str(root),ZIG_GLOBAL_CACHE_DIR=str(out/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
def run(label,argv):
 cmd=['timeout','300','prlimit','--as=34359738368','--',*map(str,argv)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=env)
 (out/(label+'.log')).write_text(r.stdout+r.stderr);commands.append({'label':label,'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'maxrss_children_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss});assert r.returncode==0,label;return r.stdout
zl=lambda xs:'['+';'.join(map(str,xs))+']'
try:
 def one(n):
  run(f'compile-{n}',[tools/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=baseline_rv64+v','-O2','-static','-ffp-contract=off','-DREG_N='+str(n),'-I'+str(a.lowered.resolve()),pkg/'difftest/rvv_intrinsics.c','-o',out/f'rvv-{n}'])
  reference=None
  for ver,q,tail in [('72',tools/'qemu-riscv64-static',''),('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',''),('11-tail1',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',',rvv_ta_all_1s=true')]:
   text=run(f'run-{n}-{ver}',[q,'-cpu',f'rv64,v=true,vlen={n},elen=64'+tail,out/f'rvv-{n}'])
   if reference is None:reference=text
   else:assert text==reference,(n,ver)
  groups={};vls=[]
  for line in reference.splitlines():
   if line.startswith('V '):vls.append(tuple(map(int,line.split()[1:])));continue
   lhs,rhs=line.split('|');vals=lhs.split();op=vals.pop(0);vl=int(vals.pop(0));sc=int(vals.pop(0));iv=list(map(int,vals));ov=list(map(int,rhs.split()));assert len(iv)==n and len(ov)==vl
   expr={'L':f'rv_vle_u8_list {vl} {zl(iv)}','S':f'rv_vse_u8_list {vl} {zl(iv)}','M':f'rv_vmax_u8_list {vl} {zl(iv)} {sc}','m':f'rv_vmin_u8_list {vl} {zl(iv)} {sc}','C':zl(iv)}[op]
   groups.setdefault(op,[]).append((expr,ov))
  counts={}
  for op,rows in groups.items():
   path=out/f'Check{n}{op}.v'
   s='From Coq Require Import ZArith List Bool Lia.\nFrom VektoRvv Require Import RvvModel.\nImport ListNotations.\nLocal Open Scope Z_scope.\n'
   s+='Fixpoint eqz (X Y:list Z) : bool := match X,Y with | nil,nil=>true | x::X,y::Y=>Z.eqb x y && eqz X Y | _,_=>false end.\n'
   terms=['eqz ('+e+') '+zl(v) for e,v in rows]
   s+='Example positive : forallb (fun b=>b) ['+';'.join(terms)+'] = true.\nProof. vm_compute;reflexivity. Qed.\n'
   e,v=rows[0];negative=[v[0]^1,*v[1:]]
   s+='Example negative : eqz ('+e+') '+zl(negative)+' = false.\nProof. vm_compute;reflexivity. Qed.\nPrint Assumptions positive.\nPrint Assumptions negative.\n'
   path.write_text(s);log=run(f'coq-{n}-{op}',['python3',pkg/'proof/coqc.py','-Q',a.coq_lib.resolve()/'VektoRvv','VektoRvv',path]);assert log.count('Closed under the global context')==2
   counts[op]=len(rows)
  path=out/f'VL{n}.v';s='From Coq Require Import ZArith Lia.\nFrom VektoRvv Require Import RvvModel.\nLocal Open Scope Z_scope.\n'
  for i,(avl,vl) in enumerate(vls):s+=f'Example vl{i} : vsetvl_rel {n} {avl} {vl}. Proof. unfold vsetvl_rel;lia. Qed.\n'
  s+='Example negative : ~ vsetvl_rel '+str(n)+' 1 0. Proof. unfold vsetvl_rel;lia. Qed.\nPrint Assumptions negative.\n'
  path.write_text(s);run(f'coq-vl-{n}',['python3',pkg/'proof/coqc.py','-Q',a.coq_lib.resolve()/'VektoRvv','VektoRvv',path]);counts['vsetvl']=len(vls)
  return n,counts
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:coverage=dict(ex.map(one,[128,256,512]))
 status={'passed':True,'proof_complete':False,'coverage':coverage,'commands':commands}
except Exception as e:status={'passed':False,'error':repr(e),'proof_complete':False,'commands':commands};raise
finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps(coverage))
