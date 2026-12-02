#!/usr/bin/env python3
"""Fresh C/QEMU reproduction only; it does not establish a kernel proof."""
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import time

PKG = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def limits():
    resource.setrlimit(resource.RLIMIT_AS, (16 * 2**30, 16 * 2**30))


def replay(out, ledger, jobs=32):
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=False)
    root = Path(ledger['repo_root'])
    zig = ledger['tools']['zig']['path']
    xnn = root / 'benchmark/XNNPACK'
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / 'zig-cache'),
               ZIG_LOCAL_CACHE_DIR=str(out / 'zig-local-cache'))
    records = []

    def run(name, argv, timeout):
        start = time.time()
        with (out / (name + '.out')).open('w') as so, (out / (name + '.err')).open('w') as se:
            try:
                p = subprocess.run(list(map(str, argv)), cwd=PKG, env=env,
                                   stdout=so, stderr=se, timeout=timeout, preexec_fn=limits)
                rc = p.returncode
            except subprocess.TimeoutExpired:
                rc = 124
        row = dict(name=name, argv=list(map(str, argv)), cwd=str(PKG), rc=rc,
                   seconds=time.time()-start, stdout_sha256=sha(out / (name+'.out')))
        records.append(row)
        if rc:
            raise RuntimeError(f'{name}: rc={rc}; see {out / (name + ".err")}')
        return (out / (name+'.out')).read_text()

    common = [zig, 'cc', '-O2', '-ffp-contract=off', '-ffunction-sections', '-fdata-sections',
              '-Wl,--gc-sections', '-static', '-I'+str(xnn),
              '-I'+str(root/'tools/rvv_ptr_lower/stub-include')]
    builds = {
        'neon': common + ['-target','aarch64-linux-musl','-DTEST_NEON',
                         'cex/runner.c', xnn/'src/microparams-init.c','-lm','-o',out/'neon'],
        'neon-lowered': common + ['-target','aarch64-linux-musl','-DTEST_NEON_LOWERED',
                         '-DQCP_XC_ALIASCHECK','cex/runner.c','proof/neon-native.c',
                         xnn/'src/microparams-init.c','-lm','-o',out/'neon-lowered'],
        'rvv': common + ['-target','riscv64-linux-musl','-mcpu=baseline+v+zvfh',
                        'cex/runner.c','impl/qs8-vlrelu.Bopt-rvv.c',
                        xnn/'src/microparams-init.c','-lm','-o',out/'rvv'],
        'lowered': common + ['-target','riscv64-linux-musl','-mcpu=baseline+v+zvfh',
                            'cex/runner.c','proof/lowered/qs8-vlrelu.Bopt-rvv.lowered.c',
                            xnn/'src/microparams-init.c','-lm','-o',out/'lowered'],
        'fixed': common + ['-target','riscv64-linux-musl','-mcpu=baseline+v+zvfh',
                          'cex/runner.c','variants/qs8-vlrelu.Bopt_fixed-rvv.c',
                          xnn/'src/microparams-init.c','-lm','-o',out/'fixed'],
        'fixed-lowered': common + ['-target','riscv64-linux-musl','-mcpu=baseline+v+zvfh',
                          'cex/runner.c','proof/fixed-lowered/qs8-vlrelu.Bopt_fixed-rvv.lowered.c',
                          xnn/'src/microparams-init.c','-lm','-o',out/'fixed-lowered']}
    passed = False
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            futures = [pool.submit(run, 'build-'+k, v, 600) for k,v in builds.items()]
            for f in futures:
                f.result()
        a = run('neon', [ledger['tools']['qemu_aarch64']['path'], out/'neon'],120)
        al = run('neon-lowered', [ledger['tools']['qemu_aarch64']['path'], out/'neon-lowered'],120)
        assert a==al, 'NEON lowering differs or alias resource check failed'
        def parse(s):
            return [list(map(int, l.split()[1:])) for l in s.splitlines() if l.startswith('RESULT ')]
        ar = parse(a)
        assert len(ar)==84 and all(r[2]==0 for r in ar), 'NEON/scalar mismatch'
        outputs = {}
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            tasks = {}
            for v in (128,256,512):
                for variant in ('rvv','lowered','fixed','fixed-lowered'):
                    for tail in (False,True):
                        name=f'{variant}-{v}-ta{int(tail)}'
                        cpu=f'rv64,v=true,vlen={v},elen=64,vext_spec=v1.0'
                        if tail:
                            cpu+=',rvv_ta_all_1s=true'
                        tasks[name]=pool.submit(run,name,[ledger['tools']['qemu_riscv64']['path'],
                                                   '-cpu',cpu,out/variant],120)
            for name,f in tasks.items():
                outputs[name]=f.result()
        for v in (128,256,512):
            for tail in (0,1):
                b = outputs[f'rvv-{v}-ta{tail}']
                assert b==outputs[f'lowered-{v}-ta{tail}'], 'lowering differs'
                assert [l for l in a.splitlines() if l.startswith('PARAM ')]==[
                    l for l in b.splitlines() if l.startswith('PARAM ')], 'init ABI differs'
                br = parse(b)
                assert len(br)==84
                assert br[0][0:5]==[0,1,1,-128,127], 'positive cex missing'
                assert br[14][0:5]==[1,1,1,127,-128], 'negative cex missing'
                assert all(r[2]==0 for r in br if r[0] in (2,4,5)), 'unexpected non-boundary mismatch'
                assert any(r[2]>0 for r in br if r[0]==3), 'second positive-boundary case missing'
                f = outputs[f'fixed-{v}-ta{tail}']
                assert f==outputs[f'fixed-lowered-{v}-ta{tail}'], 'fixed lowering differs'
                assert f==a, 'fixed variant differs from NEON'
        passed = True
        return dict(passed=True, cases_per_execution=84, executions=26,
                    boundary_counterexamples=True, lowered_matches_original=True,
                    all_neon_matches_scalar=True, fixed_matches_neon=True,
                    result='original-not-equivalent; fixed finite regressions pass')
    finally:
        (out/'results.json').write_text(json.dumps(dict(passed=passed, commands=records),indent=2)+'\n')


if __name__=='__main__':
    import argparse
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--out',required=True)
    ap.add_argument('--jobs',type=int,default=32)
    args=ap.parse_args()
    ledger=json.loads((PKG/'ledger.json').read_text())
    print(json.dumps(replay(args.out,ledger,args.jobs),indent=2))
