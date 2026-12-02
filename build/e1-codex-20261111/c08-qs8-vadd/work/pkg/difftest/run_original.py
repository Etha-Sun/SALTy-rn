#!/usr/bin/env python3
"""Finite original-source counterexample test; this is not an equivalence proof."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

WORK = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
TOOLS = ROOT / 'research/sol-pipeline-comparison-20261030/tools'
XNN = ROOT / 'benchmark/XNNPACK'
ZIG = TOOLS / 'ziglang/zig'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    p = argparse.ArgumentParser(allow_abbrev=False)
    p.add_argument('--run-dir', required=True, type=Path)
    p.add_argument('--jobs', type=int, default=32)
    p.add_argument('--lowered-dir', type=Path)
    p.add_argument('--lowered-neon-dir', type=Path)
    p.add_argument('--fixed-dir', type=Path)
    p.add_argument('--extended', action='store_true')
    args = p.parse_args()
    rd = args.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):
        p.error('run directory must be empty')
    rd.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'), ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
    status = dict(argv=[sys.executable, *sys.argv], cwd=os.getcwd(), jobs=args.jobs,
                  purpose='original-source finite counterexample reproduction', equivalence_proved=False,
                  finished=False, commands=[], sources={}, tools={})
    for f in [WORK/'difftest/original.c', WORK/'difftest/run_original.py',
              WORK/'impl/qs8-vadd-minmax.A-neon.c', WORK/'impl/qs8-vadd-minmax.Bopt-rvv.c',
              XNN/'src/microparams-init.c', XNN/'src/xnnpack/microparams.h']:
        status['sources'][str(f)] = sha(f)
    for f in [ZIG, TOOLS/'qemu-aarch64-static', TOOLS/'qemu-riscv64-static',
              TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64', TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64']:
        status['tools'][str(f)] = sha(f)
    start = time.monotonic()
    for attr in ('lowered_dir','lowered_neon_dir','fixed_dir'):
        directory = getattr(args,attr)
        if directory:
            directory = directory.resolve()
            setattr(args,attr,directory)
            for f in directory.iterdir():
                if f.is_file():
                    status['sources'][str(f)] = sha(f)

    def save():
        (rd/'status.json').write_text(json.dumps(status, indent=2)+'\n')

    def command(cmd, name, timeout, allow_failure=False):
        t = time.monotonic()
        r = subprocess.run([str(x) for x in cmd], env=env, capture_output=True, timeout=timeout)
        (rd/(name+'.stdout')).write_bytes(r.stdout)
        (rd/(name+'.stderr')).write_bytes(r.stderr)
        status['commands'].append(dict(argv=[str(x) for x in cmd], rc=r.returncode,
                                       seconds=round(time.monotonic()-t, 3), log=name))
        if r.returncode and not allow_failure:
            raise RuntimeError(f'{name}: rc={r.returncode}: {r.stderr[-1800:].decode(errors="replace")}')
        return r if allow_failure else r.stdout

    def build(item):
        side, opt = item
        target = 'aarch64-linux-musl' if side.startswith('neon') else 'riscv64-linux-musl'
        extra = ['-DTEST_NEON'] if side.startswith('neon') else ['-mcpu=baseline_rv64+v']
        if side == 'neon-low':
            extra += ['-DTEST_LOWERED_NEON','-DQCP_XC_ALIASCHECK','-I'+str(args.lowered_neon_dir)]
        if side == 'rvv-low':
            extra += ['-DTEST_LOWERED_RVV', '-I'+str(args.lowered_dir)]
        if side.startswith('fixed'):
            extra += ['-DTEST_FIXED_RVV','-I'+str(WORK/'variants')]
            if side=='fixed-low':
                extra += ['-DTEST_LOWERED_FIXED_RVV','-I'+str(args.fixed_dir)]
        if args.extended:
            extra += ['-DTEST_EXTENDED_DOMAIN']
        name = f'{side}-{opt}'
        command([ZIG, 'cc', '-target', target, *extra, '-'+opt, '-ffp-contract=off', '-static',
                 '-ffunction-sections', '-fdata-sections', '-Wl,--gc-sections',
                 '-I'+str(XNN), '-I'+str(XNN/'include'), '-I'+str(WORK/'impl'),
                 '-I'+str(ROOT/'tools/rvv_ptr_lower/stub-include'),
                 WORK/'difftest/original.c', XNN/'src/microparams-init.c', '-lm', '-o', rd/name],
                'build-'+name, 600)

    def test(item):
        name, cmd = item
        for attempt in range(1,4):
            r = command(cmd, f'run-{name}-attempt{attempt}', 120, allow_failure=True)
            if r.returncode == 0:
                break
            if r.returncode != -11 or 'q7' not in name:
                raise RuntimeError(f'{name}: rc={r.returncode}')
        else:
            raise RuntimeError(f'{name}: q7 failed all 3 attempts')
        data = r.stdout
        records = [json.loads(x) for x in data.splitlines()]
        assert len(records) == 9*(9 if args.extended else 5)*(4 if args.extended else 3)*19
        return name, records

    save()
    try:
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            sides = ['neon'] if args.extended else ['neon','rvv']
            if args.lowered_dir and not args.extended:
                sides.append('rvv-low')
            if args.lowered_neon_dir:
                sides.append('neon-low')
            if args.fixed_dir:
                sides += ['fixed','fixed-low']
            list(ex.map(build, [(s,o) for s in sides for o in ('O0','O2')]))
        configs = []
        for opt in ('O0','O2'):
            for version, sub in [('q7',''),('q11','qemu-11.1.3-dl/x/usr/bin/')]:
                suffix = '-static' if version == 'q7' else ''
                configs.append((f'neon-{opt}-{version}', [TOOLS/(sub+'qemu-aarch64'+suffix), rd/f'neon-{opt}']))
                if args.lowered_neon_dir:
                    configs.append((f'neon-low-{opt}-{version}', [TOOLS/(sub+'qemu-aarch64'+suffix), rd/f'neon-low-{opt}']))
                rv_sides=[] if args.extended else ['rvv']+(['rvv-low'] if args.lowered_dir else [])
                if args.fixed_dir:
                    rv_sides += ['fixed','fixed-low']
                for side in rv_sides:
                    for v in (128,256,512):
                        cpu = f'rv64,v=true,vlen={v},vext_spec=v1.0'
                        configs.append((f'{side}{v}-{opt}-{version}', [TOOLS/(sub+'qemu-riscv64'+suffix), '-cpu', cpu, rd/f'{side}-{opt}']))
                        if version == 'q7':
                            configs.append((f'{side}{v}-{opt}-{version}-ta1', [TOOLS/(sub+'qemu-riscv64'+suffix), '-cpu',
                                cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true', rd/f'{side}-{opt}']))
        with ThreadPoolExecutor(max_workers=args.jobs) as ex:
            results = dict(ex.map(test, configs))
        baseline = results['neon-O2-q7']
        assert all(records == baseline for name,records in results.items() if name.startswith('neon'))
        summary = {}
        for name,records in results.items():
            diff = [i for i,(a,b) in enumerate(zip(baseline,records)) if a != b]
            summary[name] = dict(cases=len(records), differing_cases=len(diff),
                                 first_difference=dict(neon=baseline[diff[0]], rvv=records[diff[0]]) if diff else None)
            if name.startswith('rvv'):
                assert diff
                assert records == results['rvv128-O2-q7'], 'target/optimization disagreement'
                # Primary witness: real init, zero inputs, shift30, ozp4, n1.
                i = next(i for i,r in enumerate(records) if (r['shift'],r['ozp'],r['mode'],r['n']) == (30,4,0,1))
                assert baseline[i]['out'] == [4] and records[i]['out'] == [0]
                assert all(a == b for a,b in zip(baseline,records) if a['ozp'] == 0)
            if name.startswith('fixed'):
                assert not diff, (name,summary[name])
        (rd/'summary.json').write_text(json.dumps(summary, indent=2)+'\n')
        status.update(finished=True, rc=0, counterexample_confirmed=not args.extended,
                      fixed_regression_passed=bool(args.fixed_dir), extended_domain=args.extended,
                      configs=len(configs), cases_per_config=len(baseline),
                      seconds=round(time.monotonic()-start,3))
        print('COUNTEREXAMPLE CONFIRMED:', len(configs), 'configs,', len(baseline), 'cases/config', flush=True)
    except Exception as e:
        status.update(finished=True, rc=1, error=repr(e), seconds=round(time.monotonic()-start,3))
        print(repr(e), file=sys.stderr)
    finally:
        save()
    return status['rc']


if __name__ == '__main__':
    raise SystemExit(main())
