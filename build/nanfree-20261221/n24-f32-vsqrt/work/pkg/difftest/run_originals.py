#!/usr/bin/env python3
"""Replay frozen kernels on two QEMU versions and three VLENs; not a proof."""
import argparse, concurrent.futures, hashlib, json, os, resource, subprocess, time
from pathlib import Path

PKG = Path(__file__).resolve().parents[1]

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--repo', type=Path, required=True)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, default=8)
    ap.add_argument('--lowered-rvv', type=Path)
    ap.add_argument('--lowered-neon', type=Path)
    args = ap.parse_args()
    out = args.run_dir.resolve()
    out.mkdir(parents=True, exist_ok=False)
    tools = args.repo.resolve()/'research/sol-pipeline-comparison-20261030/tools'
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out/'cache'), ZIG_LOCAL_CACHE_DIR=str(out/'local'))
    status = dict(partial=True, whole_kernel_verified=False, passed=False, commands=[], jobs=args.jobs)
    started = time.monotonic()
    def run(label, argv):
        cmd = ['prlimit', '--as=34359738368', '--', *map(str, argv)]
        start = time.monotonic()
        p = subprocess.run(cmd, env=env, capture_output=True, timeout=300)
        (out/(label+'.out')).write_bytes(p.stdout)
        (out/(label+'.err')).write_bytes(p.stderr)
        status['commands'].append(dict(label=label, argv=cmd, rc=p.returncode, timeout_seconds=300,
                                       seconds=time.monotonic()-start))
        if p.returncode: raise RuntimeError(label+': '+p.stderr.decode()[-2000:])
        return out/(label+'.out')
    try:
        ledger = json.loads((PKG/'ledger.json').read_text())
        for name, digest in ledger['frozen_sources_sha256'].items():
            assert hashlib.sha256((PKG/name).read_bytes()).hexdigest() == digest
        for name, target, extra in [('neon','aarch64-linux-musl',[]), ('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v'])]:
            run('build-'+name,[tools/'ziglang/zig','cc','-target',target,*extra,
                              *ledger['compiler_flags'],PKG/'difftest/originals.c','-o',out/name])
        scenarios = []
        for version, qa, qr in [('72',tools/'qemu-aarch64-static',tools/'qemu-riscv64-static'),
                               ('11',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',tools/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')]:
            scenarios.append(('neon'+version,[qa,out/'neon']))
            for vl in [128,256,512]:
                scenarios.append((f'rvv{vl}-{version}',[qr,'-cpu',f'rv64,v=true,vlen={vl},vext_spec=v1.0',out/'rvv']))
        if args.lowered_rvv and args.lowered_neon:
            rr,nd=args.lowered_rvv.resolve(),args.lowered_neon.resolve()
            harness=(PKG/'difftest/originals.c').read_text()
            lowered=(rr/'f32-vsqrt.Bopt-rvv.lowered.c').read_text()
            copy_header=(rr/'qcp_rvv_ptr_ops.h').read_text()
            assert '#include LOWERED_RVV_BODY' in harness
            assert '#include LOWERED_NEON_OPS' in harness
            assert '#include "qcp_rvv_ptr_ops.h"' in lowered
            assert 'qcp_p_copy_vfloat32m8_t(&vx, &vx_next);' in lowered
            assert 'static inline void qcp_p_copy_vfloat32m8_t(' in copy_header
            assert 'qcp_p_copy_vfloat32m8_t' not in harness
            status['generated_copy_body_executed']=True
            status['generated_copy_header_sha256']=hashlib.sha256((rr/'qcp_rvv_ptr_ops.h').read_bytes()).hexdigest()
            nc=next(nd.glob('*.normalized.c'))
            text=nc.read_text();body=text[text.index('void test_neon('):]
            (out/'neon-body.c').write_text(body)
            assert '#define qcp_copy_' not in (PKG/'difftest/originals.c').read_text()
            for name,target,extra in [
                ('neon','aarch64-linux-musl',['-DQCP_XC_ALIASCHECK',
                 '-DLOWERED_NEON_BODY="'+str(out/'neon-body.c')+'"',
                 '-DLOWERED_NEON_OPS="'+str(nd/'qcp_neon_ptr_ops.h')+'"']),
                ('rvv','riscv64-linux-musl',['-mcpu=baseline_rv64+v','-I'+str(rr),
                 '-DLOWERED_RVV_BODY="'+str(rr/'f32-vsqrt.Bopt-rvv.lowered.c')+'"'])]:
                run('build-lowered-'+name,[tools/'ziglang/zig','cc','-target',target,*extra,
                    *ledger['compiler_flags'],PKG/'difftest/originals.c','-o',out/('lowered-'+name)])
            scenarios += [(label+'-lowered',[*argv[:-1],out/('lowered-'+Path(argv[-1]).name)])
                          for label,argv in scenarios.copy()]
        with concurrent.futures.ThreadPoolExecutor(max_workers=args.jobs) as pool:
            paths = list(pool.map(lambda item: run(*item),scenarios))
        base = paths[0].read_text().splitlines()
        summaries = {}
        for path in paths:
            if path.stem.endswith('-lowered'):
                assert path.read_bytes()==(out/(path.stem[:-8]+'.out')).read_bytes(), path.name
        for path in paths:
            lines = path.read_text().splitlines()
            assert len(lines)==len(base)
            bitdiff = nonnan = 0
            witnesses = []
            for a,b in zip(base,lines):
                aa,bb=a.split(),b.split()
                assert aa[:4]==bb[:4]
                x,y=int(aa[4],16),int(bb[4],16)
                if x!=y:
                    bitdiff+=1
                    if len(witnesses)<8: witnesses.append(dict(neon=a,other=b))
                    nonnan += not ((x&0x7fffffff)>0x7f800000 and (y&0x7fffffff)>0x7f800000)
            assert nonnan==0, (path.name,nonnan)
            summaries[path.name]=dict(lanes=len(base),bit_differences=bitdiff,non_nan_differences=nonnan,witnesses=witnesses)
        status.update(regression_passed=True,summary=summaries,rc=0,
                      tool_sha256={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in
                                   {tools/'ziglang/zig',*[Path(s[1][0]) for s in scenarios]}})
    except Exception as e:
        status.update(rc=1,error=str(e),regression_passed=False)
    finally:
        status.update(seconds=time.monotonic()-started,resource_usage=list(resource.getrusage(resource.RUSAGE_CHILDREN)))
        (out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps({k:status[k] for k in ['rc','seconds','regression_passed']}))
    raise SystemExit(status['rc'])

if __name__=='__main__': main()
