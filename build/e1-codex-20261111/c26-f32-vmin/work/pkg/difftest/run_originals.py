#!/usr/bin/env python3
"""Recompile frozen original bodies and record QEMU counterexamples."""
import argparse, concurrent.futures, hashlib, json, os, resource, subprocess, sys, time
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--repo', type=Path, required=True)
p.add_argument('--out', type=Path, required=True)
p.add_argument('--jobs', type=int, default=8)
p.add_argument('--neon-dir',type=Path)
p.add_argument('--rvv-dir',type=Path)
a=p.parse_args()
root=a.repo.resolve(); out=a.out.resolve(); out.mkdir(parents=True,exist_ok=False)
pkg=Path(__file__).resolve().parents[1]; tools=root/'research/sol-pipeline-comparison-20261030/tools'
cmds=[]; start=time.time()
env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(out/'cache'),ZIG_LOCAL_CACHE_DIR=str(out/'local'))
status=dict(argv=sys.argv,jobs=a.jobs,partial=True,whole_kernel_verified=False,rc=1,commands=cmds)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(label,argv):
    command=['prlimit','--as=34359738368','--',*map(str,argv)]
    t=time.time(); r=subprocess.run(command,capture_output=True,timeout=300,env=env)
    (out/(label+'.out')).write_bytes(r.stdout); (out/(label+'.err')).write_bytes(r.stderr)
    cmds.append(dict(label=label,argv=command,rc=r.returncode,timeout=300,seconds=time.time()-t))
    if r.returncode:raise RuntimeError(label+': '+str(r.returncode))
    return label,[json.loads(s) for s in r.stdout.splitlines()]
try:
    for arch,target,flags,source in [('neon','aarch64-linux-musl',[],'A-neon'),('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'],'Bopt-rvv')]:
        argv=[tools/'ziglang/zig','cc','-target',target,*flags,'-O2','-ffp-contract=off','-fno-fast-math','-static','-include',pkg/'difftest/prelude.h',pkg/'difftest/originals.c',pkg/f'impl/f32-vmin.{source}.c','-o',out/arch]
        # Build output is not JSON.
        command=['prlimit','--as=34359738368','--',*map(str,argv)]
        r=subprocess.run(command,capture_output=True,timeout=300,env=env)
        (out/('build-'+arch+'.err')).write_bytes(r.stderr)
        cmds.append(dict(label='build-'+arch,argv=command,rc=r.returncode,timeout=300))
        if r.returncode:raise RuntimeError('build-'+arch)
    lowered=[]
    if a.neon_dir and a.rvv_dir:
        nd=a.neon_dir.resolve();rd=a.rvv_dir.resolve()
        ns=(nd/'neon-unit.normalized.c').read_text();body=ns[ns.index('void test_neon('):]
        (out/'neon-body.c').write_text(body)
        assert '#define qcp_copy_' not in (pkg/'difftest/originals.c').read_text()
        for arch,target,flags,source in [
          ('neon','aarch64-linux-musl',['-Dqcp_assert=assert','-include',nd/'qcp_neon_ptr_ops.h'],out/'neon-body.c'),
          ('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(rd)],rd/'f32-vmin.Bopt-rvv.lowered.c')]:
            argv=[tools/'ziglang/zig','cc','-target',target,*flags,'-O2','-ffp-contract=off','-fno-fast-math','-static','-include',pkg/'difftest/prelude.h',pkg/'difftest/originals.c',source,'-o',out/(arch+'-lowered')]
            command=['prlimit','--as=34359738368','--',*map(str,argv)]
            r=subprocess.run(command,capture_output=True,timeout=300,env=env)
            (out/('build-'+arch+'-lowered.err')).write_bytes(r.stderr);cmds.append(dict(argv=command,rc=r.returncode,timeout=300))
            if r.returncode:raise RuntimeError('build-'+arch+'-lowered')
    scenarios=[('neon',[tools/'qemu-aarch64-static',out/'neon'])]
    for v in [128,256,512]:
        scenarios.append((f'rvv{v}',[tools/'qemu-riscv64-static','-cpu',f'rv64,v=true,vlen={v},vext_spec=v1.0',out/'rvv']))
    if a.neon_dir and a.rvv_dir:
        scenarios += [(name+'-lowered',[*argv[:-1],out/(Path(argv[-1]).name+'-lowered')]) for name,argv in scenarios.copy()]
    with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
        results=dict(pool.map(lambda item:run(*item),scenarios))
    witnesses=[]; counts={}
    for name, rows in results.items():
        assert len(rows)==135
        for r in rows:assert r['uniform']==r['output_frame']==1
        if name.endswith('-lowered'):
            assert rows==results[name.removesuffix('-lowered')],name
            continue
        if name=='neon':continue
        diffs=0
        for x,y in zip(results['neon'],rows):
            assert (x['n'],x['case'],x['a'],x['b'])==(y['n'],y['case'],y['a'],y['b'])
            u,v=int(x['output'],16),int(y['output'],16)
            nan=lambda b:(b&0x7fffffff)>0x7f800000
            related=(u==v or (nan(u) and nan(v)) or (u&0x7fffffff)==(v&0x7fffffff)==0)
            if x['case'] in ('left_qnan','right_qnan','left_snan'):
                assert not related; diffs+=1
                if x['n']==1:witnesses.append(dict(profile=name,neon=x,rvv=y))
            else:assert related,(name,x,y)
        counts[name]=diffs
    status.update(rc=0,partial=False,counterexample_reproduced=True,conditional_regression_passed=True,comparator_original_body_executed=True,generated_copy_body_executed=bool(a.neon_dir and a.rvv_dir),witnesses=witnesses,differences=counts,rows_per_profile=135,
        source_sha256={str(p.relative_to(pkg)):sha(p) for p in sorted((pkg/'impl').glob('*.c'))},tool_sha256={str(p.relative_to(root)):sha(p) for p in [tools/'ziglang/zig',tools/'qemu-aarch64-static',tools/'qemu-riscv64-static']})
except Exception as e:status['error']=repr(e)
finally:
    status['seconds']=time.time()-start; status['children_rusage']=list(resource.getrusage(resource.RUSAGE_CHILDREN))
    (out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps({k:v for k,v in status.items() if k in ('rc','error','seconds','counterexample_reproduced','differences')}))
sys.exit(status['rc'])
