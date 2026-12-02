#!/usr/bin/env python3
"""Rebuild immutable A/Bopt and tool-generated RVV body; real instructions via QEMU."""
import argparse,concurrent.futures,hashlib,json,os,pathlib,subprocess,sys,time
P=pathlib.Path(__file__).resolve().parents[1];ROOT=pathlib.Path(json.loads((P/"ledger.json").read_text())["library"]["path"]).parents[2]
T=ROOT/'research/sol-pipeline-comparison-20261030/tools'
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',required=True);ap.add_argument('--jobs',type=int,default=32);args=ap.parse_args()
 rd=pathlib.Path(args.run_dir).resolve()
 if rd.exists() and any(rd.iterdir()):ap.error('run directory must be empty')
 rd.mkdir(parents=True,exist_ok=True);start=time.time();records=[]
 status={'argv':[sys.executable]+sys.argv,'cwd':os.getcwd(),'jobs':args.jobs,'passed':False,'partial':True,'rc':1,'commands':records,'source_hashes':{str(p.relative_to(P)):sha(p) for p in (P/'impl').glob('*.c')},'tools':{}}
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zc'),ZIG_LOCAL_CACHE_DIR=str(rd/'zc'))
 def run(cmd,log):
  t=time.time();r=subprocess.run(list(map(str,cmd)),capture_output=True,env=env,timeout=300)
  (rd/log).write_bytes(r.stdout+r.stderr)
  records.append({'argv':list(map(str,cmd)),'rc':r.returncode,'seconds':time.time()-t,'log':log})
  if r.returncode:raise RuntimeError(log+': '+r.stderr.decode(errors='replace')[-2000:])
  return r.stdout
 try:
  for name,target,extra in [('neon','aarch64-linux-musl',[]),('neon_lowered','aarch64-linux-musl',['-DNEON_LOWERED','-DQCP_XC_ALIASCHECK']),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v']),('rvv_lowered','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-DLOWERED'])]:
   run([T/'ziglang/zig','cc','-target',target,*extra,'-O2','-static','-ffp-contract=off',P/'difftest/original.c','-o',rd/name],name+'.build.log')
  configs=[('neon',[T/'qemu-aarch64-static',rd/'neon']),('neon_q11',[T/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',rd/'neon'])]
  configs.extend([('neon_lowered',[T/'qemu-aarch64-static',rd/'neon_lowered']),('neon_lowered_q11',[T/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',rd/'neon_lowered'])])
  for v in [128,256,512]:
   cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
   for variant,exe in [('rvv','rvv'),('rvv_lowered','rvv_lowered')]:
    configs.extend([(f'{variant}{v}',[T/'qemu-riscv64-static','-cpu',cpu,rd/exe]),(f'{variant}{v}_ta1',[T/'qemu-riscv64-static','-cpu',cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true',rd/exe]),(f'{variant}{v}_q11',[T/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64','-cpu',cpu,rd/exe])])
  outputs={}
  with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
   futures={pool.submit(run,cmd,name+'.out'):name for name,cmd in configs}
   for future in concurrent.futures.as_completed(futures):outputs[futures[future]]=future.result().decode().splitlines()
  ref=outputs['neon'];assert all(lines==ref for name,lines in outputs.items() if name.startswith('neon'))
  nan_count=0;finite_count=0;examples=[]
  for name,lines in outputs.items():
   assert len(lines)==len(ref)
   if name.startswith('neon'):continue
   mismatches=[]
   for left,right in zip(ref,lines):
    la=left.split();ra=right.split();assert la[:4]==ra[:4]
    bits=int(la[3],16);a=int(la[4],16);b=int(ra[4],16)
    if a!=b:
     is_nan=(bits&0x7fffffff)>0x7f800000
     assert is_nan,(name,left,right)
     assert a==((bits>>16)&0x8000)|0x7e00
     assert b==((bits>>16)&0x8000)|0x7c00
     mismatches.append({'case':int(la[0]),'n':int(la[1]),'index':int(la[2]),'input':la[3],'A':la[4],'Bopt':ra[4]})
   assert mismatches
   status.setdefault('configurations',{})[name]={'rows':len(lines),'nan_mismatches':len(mismatches),'non_nan_mismatches':0,'output_sha256':sha(rd/(name+'.out'))}
   examples=mismatches
  for v in [128,256,512]:
   for suffix in ['', '_ta1','_q11']:assert outputs[f'rvv{v}{suffix}']==outputs[f'rvv_lowered{v}{suffix}']
  status['counterexamples']=examples[:24];status['cases']=66;status['lanes_per_config']=len(ref)
  status['passed']=True;status['partial']=False;status['rc']=0
  for tool in ['ziglang/zig','qemu-aarch64-static','qemu-riscv64-static','qemu-11.1.3-dl/x/usr/bin/qemu-aarch64','qemu-11.1.3-dl/x/usr/bin/qemu-riscv64']:status['tools'][tool]=sha(T/tool)
  print(json.dumps({'passed':True,'cases':66,'lanes_per_config':len(ref),'configs':len(outputs),'first_cex':examples[0]}))
 except Exception as e:status['error']=repr(e);print(str(e),file=sys.stderr)
 finally:
  status['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 return status['rc']
if __name__=='__main__':sys.exit(main())
