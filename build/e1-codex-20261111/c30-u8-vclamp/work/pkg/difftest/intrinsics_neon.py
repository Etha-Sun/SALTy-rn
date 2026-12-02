#!/usr/bin/env python3
"""Real NEON instructions vs freshly compiled unified Coq functions and negative controls."""
import argparse,pathlib,json,subprocess,os,time,resource,concurrent.futures
p=argparse.ArgumentParser();p.add_argument('--repo',type=pathlib.Path,required=True);p.add_argument('--coq-lib',type=pathlib.Path,required=True);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--jobs',type=int,default=8);a=p.parse_args()
root=a.repo.resolve();pkg=pathlib.Path(__file__).resolve().parents[1];out=a.run_dir.resolve();out.mkdir(parents=True,exist_ok=False);tools=root/'research/sol-pipeline-comparison-20261030/tools';commands=[]
env=dict(os.environ,VEKTO_REPO_ROOT=str(root),ZIG_GLOBAL_CACHE_DIR=str(out/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
def run(label,argv):
 cmd=['timeout','300','prlimit','--as=34359738368','--',*map(str,argv)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,env=env)
 (out/(label+'.log')).write_text(r.stdout+r.stderr);commands.append({'label':label,'argv':cmd,'rc':r.returncode,'wall_seconds':time.monotonic()-t,'maxrss_children_kib':resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss});assert r.returncode==0,label;return r.stdout
shapes={'vdupq_n_u8':([1],16),'vld1q_u8':([16],16),'vld1_u8':([16],8),'vmaxq_u8':([16,16],16),'vminq_u8':([16,16],16),'vmax_u8':([8,8],8),'vmin_u8':([8,8],8),'vget_low_u8':([16],8),'vext_u8':([8,8],8),'vreinterpret_u32_u8':([8],2),'vreinterpret_u16_u8':([8],4),'vst1q_u8':([16],16),'vst1_u8':([8],8),'vst1_lane_u32':([2],4),'vst1_lane_u16':([4],2),'vst1_lane_u8':([8],1)}
def zl(xs):return '['+';'.join(map(str,xs))+']'
try:
 run('compile',[tools/'ziglang/zig','cc','-target','aarch64-linux-musl','-O2','-static','-ffp-contract=off',pkg/'difftest/neon_dt.c','-o',out/'neon-dt'])
 def one(op):
  rows=run(op+'-72',[tools/'qemu-aarch64-static',out/'neon-dt','64',op]).splitlines();assert rows.pop(0)=='FPCR 0'
  other=run(op+'-11',[tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',out/'neon-dt','64',op]).splitlines();assert other.pop(0)=='FPCR 0' and other==rows
  terms=[];expr0=expect0=None
  for row in rows:
   lh,rh=row.split('|');head=lh.split();assert head[0]==op;imm=int(head[1]);inputs=list(map(int,head[2:]));actual=list(map(int,rh.split()));sizes,n=shapes[op]
   load=op.startswith('vld');store=op.startswith('vst');off=inputs.pop(0) if load or store else 0
   assert len(inputs)==sum(sizes),(op,len(inputs),sizes)
   args=[];idx=0
   for sz in sizes:args.append(inputs[idx:idx+sz]);idx+=sz
   if load:args=[args[0][off:off+n]]
   coqargs=[str(args[0][0])] if op=='vdupq_n_u8' else [zl(xs) for xs in args]
   if op=='vext_u8' or op.startswith('vst1_lane_'):coqargs.append(str(imm))
   if store:
    assert all(x==85 for x in actual[:off]+actual[off+n:]);actual=actual[off:off+n]
   assert len(actual)==n
   expr='n_'+op+' '+' '.join('('+x+')' for x in coqargs)
   terms.append('leqb ('+expr+') '+zl(actual))
   if expr0 is None:expr0=expr;expect0=[actual[0]^1,*actual[1:]]
  assert terms
  coq='From Coq Require Import ZArith List Bool.\nFrom NeonLib Require Import NeonLib.\nImport ListNotations.\nLocal Open Scope Z_scope.\n'
  coq+='Example positive : forallb (fun b => b) ['+';'.join(terms)+'] = true.\nProof. vm_compute;reflexivity. Qed.\n'
  coq+='Example negative : leqb ('+expr0+') '+zl(expect0)+' = false.\nProof. vm_compute;reflexivity. Qed.\nPrint Assumptions positive.\nPrint Assumptions negative.\n'
  (out/(op+'.v')).write_text(coq)
  log=run(op+'-coq',['python3',pkg/'proof/coqc.py','-Q',a.coq_lib.resolve()/'NeonLib','NeonLib',out/(op+'.v')]);assert log.count('Closed under the global context')==2
  return op,len(rows)
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:coverage=dict(ex.map(one,shapes))
 status={'passed':True,'proof_complete':False,'coverage':coverage,'negative_controls':len(coverage),'commands':commands}
except Exception as e:
 status={'passed':False,'proof_complete':False,'error':repr(e),'commands':commands};raise
finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(sum(coverage.values()),'NEON cases; all model and mutation checks passed.')
