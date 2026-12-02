#!/usr/bin/env python3
import hashlib,json,os,pathlib,subprocess,time
ROOT=pathlib.Path(__file__).resolve().parents[1]
import sys
sys.path.insert(0,str(ROOT/'proof'))
from environment import repo_root
REPO=repo_root(ROOT)
T=REPO/'research/sol-pipeline-comparison-20261030/tools'
def run(rd, lowered=False):
 rd=pathlib.Path(rd).resolve();rd.mkdir(parents=True,exist_ok=True)
 records=[]
 def call(cmd,log,env=None):
  st=time.time();p=subprocess.run([str(x) for x in cmd],capture_output=True,env=env,timeout=300)
  (rd/log).write_bytes(p.stdout);(rd/(log+'.err')).write_bytes(p.stderr)
  records.append({'command':[str(x) for x in cmd],'rc':p.returncode,'seconds':time.time()-st,'stdout':log,'stderr':log+'.err','sha256':hashlib.sha256(p.stdout).hexdigest()})
  if p.returncode: raise RuntimeError(p.stderr.decode(errors='replace')[-3000:])
  return p.stdout
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zigcache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zigcache'))
 for arch,target,extra in [('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
  call([T/'ziglang/zig','cc','-target',target,*extra,'-O2',*(['-DLOWERED','-DQCP_XC_ALIASCHECK'] if lowered else []),'-static','-ffp-contract=off','-I',REPO/'benchmark/XNNPACK','-I',REPO/'benchmark/XNNPACK/include','-I',ROOT/'tools/rvv_ptr_lower/stub-include',ROOT/'cex/originals.c',ROOT/'cex/comparator-native.c','-o',rd/arch,'-lm'],arch+'.build',env)
 outputs={}
 for name,q in [('neon','qemu-aarch64-static'),('neon-q11','qemu-11.1.3-dl/x/usr/bin/qemu-aarch64')]: outputs[name]=call([T/q,rd/'neon'],name+'.out')
 for v in (128,256,512):
  cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
  for suffix,q,tail in [('', 'qemu-riscv64-static',''),('-ta1','qemu-riscv64-static',',rvv_ta_all_1s=true,rvv_ma_all_1s=true'),('-q11','qemu-11.1.3-dl/x/usr/bin/qemu-riscv64','')]:
   name=f'rvv{v}{suffix}';outputs[name]=call([T/q,'-cpu',cpu+tail,rd/'rvv'],name+'.out')
 ref=[l.split() for l in outputs['neon'].decode().splitlines()]
 assert all(l[0]!='tie' or set(l[2:])=={'1'} for l in ref)
 summary={}
 for name,raw in outputs.items():
  rows=[l.split() for l in raw.decode().splitlines()];assert len(rows)==len(ref)
  count=0;mx=0
  for a,b in zip(ref,rows):
   h=2 if a[0]=='tie' else 3
   assert a[:h]==b[:h] and len(a)==len(b)
   if name.startswith('rvv') and a[0]=='tie':assert set(b[h:])=={'2'}
   ds=[abs(int(x)-int(y)) for x,y in zip(a[h:],b[h:])];count+=sum(d!=0 for d in ds);mx=max(mx,max(ds))
  if name.startswith('neon'):assert count==0
  else:assert count>0 and mx==1
  summary[name]={'differences_to_neon':count,'max_abs_difference':mx}
 result={'whole_kernel_verified':False,'original_strict_counterexample_reproduced':True,'finite_tolerance_test_only':True,'counterexample':{'a':1,'b':1,'az':0,'bz':0,'scale_bits':'0x3f000000','oz':1,'min':-128,'max':127,'A':1,'Bopt':2},'configs':summary,'records':records}
 (rd/'cex-status.json').write_text(json.dumps(result,indent=2));return result
if __name__=='__main__':
 import sys
 print(json.dumps(run(sys.argv[1], '--lowered' in sys.argv)['configs'],indent=2))
