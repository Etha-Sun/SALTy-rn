#!/usr/bin/env python3
"""Execute frozen original bodies. Finite regression, never a proof."""
import argparse, concurrent.futures, hashlib, json, os, resource, struct, subprocess, time
from pathlib import Path
p=argparse.ArgumentParser(); p.add_argument('--repo',type=Path,required=True); p.add_argument('--out',type=Path,required=True);p.add_argument('--jobs',type=int,default=8);p.add_argument('--neon-lower',type=Path);p.add_argument('--rvv-lower',type=Path);a=p.parse_args()
pkg=Path(__file__).resolve().parents[1];out=a.out.resolve();out.mkdir(parents=True,exist_ok=False)
tools=a.repo.resolve()/'research/sol-pipeline-comparison-20261030/tools'
status=dict(partial=True,whole_kernel_verified=False,commands=[],argv=__import__('sys').argv)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(out/'zig-local'))
def run(label,cmd):
    argv=['timeout','300','prlimit','--as=34359738368','--',*map(str,cmd)];start=time.monotonic()
    z=subprocess.run(argv,env=env,capture_output=True)
    (out/(label+'.out')).write_bytes(z.stdout);(out/(label+'.err')).write_bytes(z.stderr)
    status['commands'].append(dict(label=label,argv=argv,rc=z.returncode,seconds=time.monotonic()-start,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
    assert z.returncode==0,(label,z.returncode)
    return z.stdout
try:
    for name,target,extra in [('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
        run('build-'+name,[tools/'ziglang/zig','cc','-target',target,*extra,'-static','-O2','-fno-fast-math','-ffp-contract=off',pkg/'difftest/originals.c','-o',out/name])
    binaries=['neon','rvv']
    if a.neon_lower and a.rvv_lower:
        nr=a.neon_lower.resolve();rr=a.rvv_lower.resolve()
        text=(nr/'neon.normalized.c').read_text();body=text[text.index('void test_neon('):]
        (out/'neon-body.c').write_text(body)
        for name,target,extra in [
          ('neon-lowered','aarch64-linux-musl',['-DQCP_XC_ALIASCHECK','-DLOWERED_NEON_BODY="'+str(out/'neon-body.c')+'"','-DLOWERED_NEON_OPS="'+str(nr/'qcp_neon_ptr_ops.h')+'"']),
          ('rvv-lowered','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(rr),'-DLOWERED_RVV_BODY="'+str(rr/'f32-vmulc.Bopt-rvv.lowered.c')+'"'])]:
            run('build-'+name,[tools/'ziglang/zig','cc','-target',target,*extra,'-static','-O2','-fno-fast-math','-ffp-contract=off',pkg/'difftest/originals.c','-o',out/name])
        binaries+=['neon-lowered','rvv-lowered']
        status['generated_wrapper_bodies_executed']=True
        status['copy_helpers_required']=False
    scenarios=[]
    for name in binaries:
      for version,qa,qr in [('72',tools/'qemu-aarch64-static',tools/'qemu-riscv64-static'),('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
        if name.startswith('neon'):scenarios.append((name+'-'+version,[qa,out/name]))
        else:
          for v in [128,256,512]:
            cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'
            scenarios.append((f'{name}{v}-{version}',[qr,'-cpu',cpu,out/name]))
            if version=='72':scenarios.append((f'{name}{v}-{version}-ta1',[qr,'-cpu',cpu+',rvv_ta_all_1s=true',out/name]))
    # All scenarios execute identical deterministic input cases.
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex: data=list(ex.map(lambda s:run(*s),scenarios))
    words=[struct.unpack('<'+'I'*(len(d)//4),d) for d in data];ref=words[0]
    def nan(x):return x&0x7fffffff>0x7f800000
    def related(x,y):return x==y or (nan(x) and nan(y))
    comparisons={}
    for (label,_),xs in zip(scenarios[1:],words[1:]):
        assert len(xs)==len(ref)
        bit=[i for i,(x,y) in enumerate(zip(ref,xs)) if x!=y]
        bad=[i for i in bit if not related(ref[i],xs[i])]
        comparisons[label]=dict(lanes=len(xs),bit_differences=len(bit),observation_differences=len(bad),first_bit_difference=None if not bit else dict(index=bit[0],neon=hex(ref[bit[0]]),rvv=hex(xs[bit[0]])))
        assert not bad,(label,bad[:5])
    status.update(rc=0,partial=False,regression_passed=True,comparisons=comparisons,batches_per_arch=3000,scenarios=len(scenarios))
except Exception as e:status.update(rc=1,error=repr(e))
finally:(out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:v for k,v in status.items() if k!='commands'},indent=2));raise SystemExit(status['rc'])
