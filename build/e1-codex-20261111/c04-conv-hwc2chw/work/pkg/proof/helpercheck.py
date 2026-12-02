from pathlib import Path
import argparse,subprocess,json,os,time,hashlib,concurrent.futures
import sys
P=Path(__file__).resolve().parents[1];from paths import ROOT as R
TOOLS=R/'research/sol-pipeline-comparison-20261030/tools';p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,choices=[32],required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--header-root',type=Path,required=True);o=p.parse_args();rd=o.run_dir.resolve();rd.mkdir(exist_ok=False);records=[]
import atexit
state=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,rc=1,commands=records)
def save(): (rd/'status.json').write_text(json.dumps(state,indent=2)+'\n')
atexit.register(save)
hd=o.header_root.resolve();source=P/'difftest/helpers.c';text=source.read_text();assert '#include "qcp_rvv_ptr_ops.h"'in text and '#include "qcp_neon_ptr_ops.h"'in text
for name in ['qcp_copy_float32x4_t','qcp_p_copy_vint32m1_t','qcp_p_copy_vfloat32m1_t']:assert text.count(name)==1 and '#define '+name not in text
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def cmd(args,label):
 t=time.monotonic();full=['/usr/bin/prlimit','--as=68719476736','--core=0:0','--','/usr/bin/timeout','--kill-after=10s','300',*map(str,args)];r=subprocess.run(full,cwd=rd,capture_output=True,text=True,env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local')));(rd/(label+'.stdout')).write_text(r.stdout);(rd/(label+'.stderr')).write_text(r.stderr);rec=dict(command=full,rc=r.returncode,seconds=time.monotonic()-t);records.append(rec);save();assert r.returncode==0,(label,r.stderr[-1800:]);return rec,r.stdout
items=[(isa,opt)for isa in ['neon','rvv']for opt in ['O0','O2']]
def build(item):
 isa,opt=item;exe=rd/(isa+'-'+opt+'.elf');c=[TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl'if isa=='neon'else'riscv64-linux-musl','-'+opt,'-static','-ffp-contract=off','-fno-fast-math','-UNDEBUG','-I',R/'benchmark/XNNPACK','-I',hd/isa]
 if isa=='rvv':c+=['-mcpu=baseline_rv64+v','-DTEST_RVV']
 else:c+=['-DQCP_XC_ALIASCHECK']
 rec,_=cmd(c+[source,'-o',exe],isa+'-'+opt+'-build');return isa,opt,exe,rec
with concurrent.futures.ThreadPoolExecutor(max_workers=32)as pool:built=list(pool.map(build,items))

def expected(isa,vlen):
 st=0x004c0438;h=1469598103934665603;mask=(1<<64)-1
 def nxt():
  nonlocal st
  st^=(st<<13)&0xffffffff;st^=st>>17;st^=(st<<5)&0xffffffff;return st
 def rec(v):
  nonlocal h
  h=((h^v)*1099511628211)&mask
 for k in range(4096):
  a=(nxt()<<32)|nxt();b=(nxt()<<32)|nxt();rec(max(a-b,0));rec(a-a%4)
 if isa=='neon':
  for k in range(4096):
   for j in range(4):rec(nxt())
 else:
  for vl in range(1,vlen//32+1):
   for k in range(256):
    for j in range(vl):v=nxt();rec(v);rec(v)
 return 'HELPERS_OK %016x\n'%h
configs=[(isa,opt,exe,q,vlen)for isa,opt,exe,_ in built for q in [7,11]for vlen in ([0]if isa=='neon'else[128,256,512])]
def execute(x):
 isa,opt,exe,q,vl=x;arch='aarch64'if isa=='neon'else'riscv64';qemu=TOOLS/(('qemu-'+arch+'-static')if q==7 else('qemu-11.1.3-dl/x/usr/bin/qemu-'+arch));c=[qemu]
 if isa=='rvv':c+=['-cpu','rv64,v=true,vlen=%d,vext_spec=v1.0'%vl]
 rec,out=cmd(c+[exe],f'{isa}-{opt}-q{q}-v{vl}');assert out==expected(isa,vl),(x,out,expected(isa,vl));return rec
with concurrent.futures.ThreadPoolExecutor(max_workers=32)as pool:list(pool.map(execute,configs))
s=dict(argv=[sys.executable,*sys.argv],jobs=32,partial=True,rc=3,helper_difftest_passed=True,configurations=len(configs),source_sha256=sha(source),header_sha256={isa:sha(hd/isa/('qcp_'+isa+'_ptr_ops.h'))for isa in ['neon','rvv']},XNNPACK_math_sha256=sha(R/'benchmark/XNNPACK/src/xnnpack/math.h'),ordinary_scalar_body_redefined=False,generated_copy_body_redefined=False,commands=records);state.update(s);save();print('Helper original-body differential passed',len(configs),'configurations; partial rc=3');raise SystemExit(3)
