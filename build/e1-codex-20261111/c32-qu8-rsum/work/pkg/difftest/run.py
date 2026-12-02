"""Original C bodies, finite exact-bit reduction regression; not a proof."""
import argparse,concurrent.futures,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'proof'))
from paths import PKG,TOOLS
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);p.add_argument('--lower-neon');p.add_argument('--lower-rvv');a=p.parse_args()
r=Path(a.run_dir).resolve();r.mkdir(parents=True,exist_ok=False)
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(r/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(r/'zig-local'))
records=[];start=time.monotonic()
s={'partial':True,'whole_kernel_verified':False,'argv':sys.argv,'commands':records,'jobs':a.jobs,'rc':3}
def run(name,cmd,limit=300):
    cmd=['prlimit','--as=34359738368','--',*map(str,cmd)];t=time.monotonic()
    with (r/(name+'.out')).open('w') as out,(r/(name+'.err')).open('w') as err:
        p=subprocess.run(cmd,stdout=out,stderr=err,env=env,timeout=limit)
    records.append(dict(name=name,argv=cmd,rc=p.returncode,seconds=time.monotonic()-t,timeout=limit))
    if p.returncode: raise RuntimeError(f'{name}: rc={p.returncode}')
    return r/(name+'.out')
try:
    for name,target,extra in [('neon','aarch64-linux-musl',[]),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
        run('build-'+name,[TOOLS/'ziglang/zig','cc','-target',target,*extra,'-O2','-static','-ffp-contract=off',PKG/'difftest/originals.c','-o',r/name])
    cases=[('neon',[TOOLS/'qemu-aarch64-static',r/'neon'])]
    for v in [128,256,512]:
        for tail in [False,True]:
            cpu=f'rv64,v=true,vlen={v},vext_spec=v1.0'+(',rvv_ta_all_1s=true' if tail else '')
            cases.append((f'rvv{v}-tail{int(tail)}',[TOOLS/'qemu-riscv64-static','-cpu',cpu,r/'rvv']))
    if a.lower_neon or a.lower_rvv:
        assert a.lower_neon and a.lower_rvv
        nd,rd=Path(a.lower_neon).resolve(),Path(a.lower_rvv).resolve()
        nc=next(nd.glob('*.normalized.c'));body=nc.read_text();body=body[body.index('void test_neon('):]
        (r/'neon-body.c').write_text(body)
        assert '#define qcp_copy_' not in (PKG/'difftest/originals.c').read_text()
        for name,target,extra in [
            ('neon','aarch64-linux-musl',['-DLOWERED_NEON_BODY="'+str(r/'neon-body.c')+'"','-DLOWERED_NEON_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"']),
            ('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(rd),'-DLOWERED_RVV_BODY="'+str(rd/'qu8-rsum.Bopt-rvv.lowered.c')+'"'])]:
            run('build-lowered-'+name,[TOOLS/'ziglang/zig','cc','-target',target,*extra,'-O2','-static','-ffp-contract=off',PKG/'difftest/originals.c','-o',r/('lowered-'+name)])
        cases += [(label+'-lowered',[*cmd[:-1],r/('lowered-'+Path(cmd[-1]).name)]) for label,cmd in cases.copy()]
        s['generated_copy_bodies_executed']=True
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        outputs=list(pool.map(lambda c:run(*c),cases))
    first=outputs[0].read_bytes();assert len(first.splitlines())==1020
    assert all(p.read_bytes()==first for p in outputs),'A/Bopt mismatch'
    s.update(rc=0,partial=False,finite_regression_passed=True,cases_per_scenario=1020,scenarios=len(cases),output_sha256=hashlib.sha256(first).hexdigest())
except Exception as e:s.update(rc=1,error=str(e))
finally:
    s['seconds']=time.monotonic()-start;s['resource_children']=list(resource.getrusage(resource.RUSAGE_CHILDREN));(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print(json.dumps({k:v for k,v in s.items() if k not in ['commands','resource_children']}));sys.exit(s['rc'])
