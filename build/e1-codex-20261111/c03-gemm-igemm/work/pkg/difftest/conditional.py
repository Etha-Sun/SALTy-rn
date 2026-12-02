#!/usr/bin/env python3
"""Execute original bodies under sampled C-017b conditions; no proof claim."""
import argparse
import concurrent.futures as cf
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=False)
    spec = importlib.util.spec_from_file_location('data', PKG / 'difftest/original_data.py')
    data = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(data)
    env = json.loads((PKG / 'environment.json').read_text())
    for name, path in env['native_tools'].items():
        setattr(data, name, Path(path))
    for name, digest in data.SOURCE_SHA.items():
        assert hashlib.sha256((PKG / 'impl' / name).read_bytes()).hexdigest() == digest
    datasets = {}
    for kernel in ('gemm', 'igemm'):
        indirect = kernel == 'igemm'
        cs = [c for c in data.cex_cases(indirect) if c['kind'] == 'control'] + data.regression(indirect)
        cs += [
            data.case('safe_infinite_bias', a=[0] * 4, bias=[0x7f800000], weights=[data.fb(1)]),
            data.case('safe_infinite_input', a=[0x7f800000] * 4, bias=[0], weights=[data.fb(1)],
                      lo=0xff800000, hi=0x7f800000),
            data.case('safe_infinite_weight', a=[data.fb(1)] * 4, bias=[0], weights=[0x7f800000],
                      lo=0xff800000, hi=0x7f800000),
            data.case('safe_negative_infinite_weight', a=[data.fb(1)] * 4, bias=[0], weights=[0xff800000],
                      lo=0xff800000, hi=0x7f800000),
            data.case('finite_operands_overflow', k=4, a=[0x7f7fffff] * 16, bias=[0],
                      weights=[data.fb(2), data.fb(-2), data.fb(2), data.fb(-2)],
                      lo=0xff800000, hi=0x7f800000),
        ]
        for c in cs:
            values = [c['lo'], c['hi'], *c['a'], *c['zero'], *c['bias'], *c['weights']]
            assert all(x & 0x7f800000 != 0x7f800000 or x & 0x7fffff == 0 for x in values)
            assert all(x == 0 for x in c['zero']), 'operator zero-init condition'
        datasets[kernel] = cs
        (rd / (kernel + '.cases.json')).write_bytes(data.dump(cs))
        data.write_input(rd / (kernel + '.in'), cs, indirect)
    state = dict(argv=[sys.executable, *sys.argv], jobs=32, formal_complete=False,
                 scope='sampled original C bodies with scalar-oracle prefix check; not a proof',
                 rc=1, passed=False, commands=[], runs=[], sources=data.SOURCE_SHA,
                 compiler_premises=['-ffp-contract=off', '-fno-fast-math', '-fno-strict-aliasing'])
    start = time.monotonic()

    def command(cmd, label, limit, cmd_env=None):
        tick = time.monotonic()
        result = subprocess.run(cmd, capture_output=True, env=cmd_env, timeout=limit + 30)
        (rd / (label + '.stdout')).write_bytes(result.stdout)
        (rd / (label + '.stderr')).write_bytes(result.stderr)
        state['commands'].append(dict(argv=cmd, rc=result.returncode, seconds=time.monotonic() - tick,
                                      timeout_seconds=limit, log=label))
        assert result.returncode == 0, (label, result.returncode)
        return result.stdout

    def build(task):
        k, side, opt = task
        label = '_'.join(task)
        cmd_env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(rd / (label + '_cache')),
                       ZIG_LOCAL_CACHE_DIR=str(rd / (label + '_cache')))
        cmd = ['/usr/bin/timeout', '--kill-after=10', '300', str(data.ZIG), 'cc', '-target',
               'riscv64-linux-musl' if side == 'rvv' else 'aarch64-linux-musl']
        if side == 'rvv':
            cmd += ['-mcpu=baseline_rv64+v', '-DSIDE_RVV']
        if k == 'igemm':
            cmd += ['-DINDIRECT']
        cmd += ['-' + opt, *state['compiler_premises'], '-static',
                str(PKG / 'difftest/conditional_kernel.c'), '-o', str(rd / label), '-lm']
        command(cmd, 'build_' + label, 300, cmd_env)
        return task, rd / label

    def execute(task):
        k, side, opt, config, cmd = task
        label = '_'.join((k, side, opt, config))
        output = command(['/usr/bin/timeout', '--kill-after=10', '90', *cmd,
                          str(rd / (k + '.in'))], 'run_' + label, 90)
        rows = [json.loads(line) for line in output.splitlines()]
        assert len(rows) == len(datasets[k])
        for i, (c, row) in enumerate(zip(datasets[k], rows)):
            assert row['index'] == i and all(row[x] for x in ('inputs', 'guards', 'pack', 'prefix_non_nan')), (label, c['name'], row)
            assert len(row['bits']) == len(row['oracle']) == c['mr'] * c['n']
            assert all(data.related(a, b) for a, b in zip(row['bits'], row['oracle'])), (label, c['name'], row)
        return label, rows

    try:
        tasks = [(k, side, opt) for k in datasets for side in ('neon', 'rvv') for opt in ('O0', 'O2')]
        with cf.ThreadPoolExecutor(max_workers=32) as pool:
            binaries = list(pool.map(build, tasks))
        run_tasks = [(k, side, opt, config, cmd) for (k, side, opt), binary in binaries
                     for config, cmd in data.configs(binary, side).items()]
        with cf.ThreadPoolExecutor(max_workers=32) as pool:
            results = dict(pool.map(execute, run_tasks))
        for k, cs in datasets.items():
            for label, rows in results.items():
                if not label.startswith(k + '_rvv_'):
                    continue
                opt = label.split('_')[2]
                baseline = results[f'{k}_neon_{opt}_q7']
                assert all(all(data.related(a, b) for a, b in zip(x['bits'], y['bits']))
                           for x, y in zip(rows, baseline))
        state['runs'] = [dict(config=key, cases=len(rows), outputs=sum(len(r['bits']) for r in rows))
                         for key, rows in results.items()]
        (rd / 'outputs.json').write_bytes(data.dump(results))
        state.update(rc=0, passed=True, prefix_non_nan_checked=True, configurations=len(results))
        print('PASS sampled C-017b native comparisons:', len(results), 'configurations')
    except Exception as exc:
        state['error'] = repr(exc)
        print(repr(exc), file=sys.stderr)
    finally:
        state['seconds'] = time.monotonic() - start
        (rd / 'status.json').write_bytes(data.dump(state))
    return state['rc']


if __name__ == '__main__':
    sys.exit(main())
