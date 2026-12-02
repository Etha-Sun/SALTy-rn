#!/usr/bin/env python3
from pathlib import Path
import sys,subprocess,json,os,time,resource
P=Path(__file__).resolve().parents[1]
R=Path(os.environ['VEKTO_ROOT']) if 'VEKTO_ROOT' in os.environ else next(p for p in P.parents if (p/'.local/qcp/env-exec.sh').exists())
T=R/'research/sol-pipeline-comparison-20261030/tools'
out,nd,rd=map(lambda x:Path(x).resolve(),sys.argv[1:]);out.mkdir(exist_ok=False)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
s=dict(partial=True,passed=False,commands=[])
def run(label,cmd):
 cmd=list(map(str,cmd));t=time.monotonic();p=subprocess.run(cmd,capture_output=True,text=True,env=env,timeout=300)
 (out/(label+'.log')).write_text(p.stdout+p.stderr)
 s['commands'].append(dict(argv=cmd,rc=p.returncode,seconds=time.monotonic()-t,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
 assert p.returncode==0,(label,p.stderr[-2000:]);return p.stdout
try:
 body=next(nd.glob('*.normalized.c')).read_text();body=body[body.index('void test_neon('):]
 (out/'neon-body.c').write_text(body)
 assert '#define qcp_copy_' not in (P/'difftest/regression.c').read_text()
 for arch,target,extra in [('neon','aarch64-linux-musl',['-DQCP_XC_ALIASCHECK','-DLOWERED_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"','-DLOWERED_BODY="'+str(out/'neon-body.c')+'"']),('rvv','riscv64-linux-musl',['-mcpu=generic_rv64+m+a+f+d+c+v','-I'+str(rd),'-DLOWERED_BODY="'+str(rd/'f32-vmax.Bopt-rvv.lowered.c')+'"'])]:
  run('compile-'+arch,[T/'ziglang/zig','cc','-target',target,*extra,'-O3','-UNDEBUG','-fno-fast-math','-ffp-contract=off','-static',P/'difftest/regression.c','-o',out/arch])
  for vl in ([None] if arch=='neon' else [128,256,512]):
   txt=run(arch+str(vl or ''),[T/('qemu-aarch64-static' if arch=='neon' else 'qemu-riscv64-static'),'-cpu','max' if vl is None else f'rv64,v=true,vlen={vl},elen=64,vext_spec=v1.0',out/arch]); data=json.loads(txt)
   assert data['calls']==8320 and data['exact_bits_passed']
 s.update(passed=True,partial=False,whole_kernel_verified=False)
finally:(out/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print('Original and generated bodies: all non-NaN bit regressions passed.')
