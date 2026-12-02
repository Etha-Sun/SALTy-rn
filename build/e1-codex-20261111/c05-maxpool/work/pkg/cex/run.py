#!/usr/bin/env python3
"""Original-body execution gate, adapted from W14 cexrun / W22 kernel_run.

No QCP/Coq, lowering or kernel rewriting. Default checks the sealed expected.json.
--record-expected is a separate, explicit maintainer bootstrap operation.
Standalone success returns 3 (partial whole-kernel verification), failure returns 1.
run_gate() may be incorporated into the future complete proof/check.py.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

from cases import cases, protocol, control_oracle

WORK = Path(__file__).resolve().parents[1]
REPO = Path(json.loads((WORK/'ledger.json').read_text())['pinned_tools']['env_exec']['path']).parents[2]
TOOLS = REPO / 'research/sol-pipeline-comparison-20261030/tools'
PINS = {'impl/f32-maxpool.A-neon.c': 'c90b55eac3dd217b87d0a05a10b1335852a6922e41d8b622fb0eb06c13ad42f5',
        'impl/f32-maxpool.Bopt-rvv.c': 'e967c8904dfa8532069787c849181713a93e3a0f1c9ff62dd200d71ecd1392ca'}


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def encoded(obj):
    return (json.dumps(obj, ensure_ascii=False, sort_keys=True, separators=(',', ':')) + '\n').encode()


def run_gate(run, jobs=32, record=False):
    run = Path(run).resolve()
    if jobs != 32:
        raise ValueError('User policy: --jobs 32')
    if run != WORK and WORK not in run.parents:
        raise ValueError('Run directory must be inside this worker work/')
    if run.exists() and any(run.iterdir()):
        raise ValueError('Run directory must be empty; historical evidence is immutable')
    run.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(run / 'zig-cache-global'),
               ZIG_LOCAL_CACHE_DIR=str(run / 'zig-cache-local'))
    status = dict(scope='phase2a_original_kernel_execution', started_utc=datetime.now(timezone.utc).isoformat(),
                  jobs=jobs, commands=[], execution_gate_passed=False, partial=True,
                  passed=False, whole_kernel_verified=False, qcp_or_coq_run=False,
                  expected_update_requested=record, source_sha256=PINS,
                  entrypoint_argv=[sys.executable, *sys.argv],
                  cache_environment={k: env[k] for k in ('ZIG_GLOBAL_CACHE_DIR', 'ZIG_LOCAL_CACHE_DIR')})
    def save():
        (run / 'status.json').write_text(json.dumps(status, indent=2) + '\n')

    def execute(label, command, stdin=b'', timeout=180):
        t = time.monotonic()
        entry = dict(label=label, argv=[str(x) for x in command], cwd=str(WORK),
                     timeout_seconds=timeout, started_utc=datetime.now(timezone.utc).isoformat())
        try:
            r = subprocess.run(entry['argv'], input=stdin, cwd=WORK, env=env,
                               capture_output=True, timeout=timeout)
            entry['returncode'] = r.returncode
            out, err = r.stdout, r.stderr
        except subprocess.TimeoutExpired as e:
            entry['returncode'] = 124
            out, err = e.stdout or b'', e.stderr or b''
        entry['seconds'] = time.monotonic() - t
        (run / (label + '.stdout')).write_bytes(out)
        (run / (label + '.stderr')).write_bytes(err)
        status['commands'].append(entry)
        if entry['returncode'] != 0:
            raise RuntimeError('%s failed rc=%s: %s' % (label, entry['returncode'], err[-1800:].decode(errors='replace')))
        return out

    try:
        for name, pin in PINS.items():
            assert sha(WORK / name) == pin, 'Frozen source changed: ' + name
        fixture = WORK / 'cex/cases.json'
        fixture_bytes = encoded(cases())
        assert fixture.read_bytes() == fixture_bytes, 'Case generator/fixture disagree'
        ds = json.loads(fixture_bytes)
        stdin = protocol(ds).encode()
        (run / 'stdin.txt').write_bytes(stdin)
        status['case_count'] = len(ds)
        status['input_protocol_sha256'] = hashlib.sha256(stdin).hexdigest()
        tools = {'zig': TOOLS / 'ziglang/zig', 'a7': TOOLS / 'qemu-aarch64-static',
                 'r7': TOOLS / 'qemu-riscv64-static',
                 'a11': TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64',
                 'r11': TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'}
        identity = {name: dict(path=str(p), sha256=sha(p)) for name, p in tools.items()}
        lock = json.loads((WORK / 'cex/tools.json').read_text())
        assert {name: d['sha256'] for name, d in identity.items()} == lock['sha256'], 'Tool pin mismatch'
        for name, p in tools.items():
            identity[name]['version'] = execute('version-' + name, [p, 'version' if name == 'zig' else '--version']).decode().splitlines()[0]
        status['tools'] = identity
        flags = ['-std=c11', '-static', '-fno-fast-math', '-ffp-contract=off', '-Wall', '-Wextra']
        status['compiler_flags'] = flags
        status['harness_sha256'] = sha(WORK / 'cex/harness.c')
        status['runner_sha256'] = sha(__file__)
        status['cases_generator_sha256'] = sha(WORK / 'cex/cases.py')
        exes = {}
        # Four independent compiler invocations; configured worker pool remains 32.
        def compile_one(item):
            side, opt = item
            exe = run / ('%s-%s.elf' % (side, opt))
            target = 'aarch64-linux-musl' if side == 'A' else 'riscv64-linux-musl'
            cmd = [tools['zig'], 'cc', '-target', target]
            if side == 'B':
                cmd += ['-mcpu=baseline_rv64+v']
            cmd += flags + ['-' + opt, '-DTEST_NEON' if side == 'A' else '-DTEST_RVV',
                            WORK / 'cex/harness.c', '-o', exe]
            execute('compile-%s-%s' % (side, opt), cmd, timeout=120)
            return (side, opt), exe
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            for key, exe in pool.map(compile_one, [(s, o) for s in ('A', 'B') for o in ('O0', 'O2')]):
                exes[key] = exe
        configs = []
        for opt in ('O0', 'O2'):
            for ver in (7, 11):
                configs.append(('A-%s-q%d' % (opt, ver), tools['a%d' % ver], [], exes['A', opt]))
                for vlen in (128, 256, 512):
                    for tail in ('false', 'true'):
                        cpu = 'rv64,v=true,vlen=%d,elen=64,vext_spec=v1.0,rvv_ta_all_1s=%s' % (vlen, tail)
                        configs.append(('B-%s-q%d-v%d-ta%s' % (opt, ver, vlen, tail),
                                        tools['r%d' % ver], ['-cpu', cpu], exes['B', opt]))
        def execute_config(conf):
            key, emulator, extra, exe = conf
            stdout = execute(key, [emulator, *extra, exe], stdin)
            result = [json.loads(line) for line in stdout.splitlines()]
            assert len(result) == len(ds), key + ': case count'
            for d, r in zip(ds, result):
                assert r['id'] == d['id'] and r['frame_ok'] and r['table_ok'], (key, d['id'], r)
                assert len(r['bits']) == d['pixels'] * d['channels'], (key, d['id'])
                if d['kind'] in ('finite_control', 'ordered_special_control'):
                    assert r['bits'] == control_oracle(d), (key, d['id'], 'independent control oracle mismatch')
            return key, stdout.decode()
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = dict(pool.map(execute_config, configs))
        # Explicit counterexample assertions, independent of the expected snapshot.
        a = {r['id']: r for r in map(json.loads, results['A-O2-q7'].splitlines())}
        assert a['nan_first']['bits'] == ['7fc12345']
        bkeys = [key for key in results if key.startswith('B-')]
        for key in bkeys:
            b = {r['id']: r for r in map(json.loads, results[key].splitlines())}
            assert b['nan_first']['bits'] == ['3f800000'], key
        for key, value in results.items():
            side = key[0]
            assert value == results['A-O2-q7' if side == 'A' else 'B-O2-q7-v128-tafalse'], 'Configuration-dependent results: ' + key
        actual = dict(schema=1, source_sha256=PINS, cases_sha256=sha(fixture), results=results)
        expected = WORK / 'cex/expected.json'
        if record:
            if expected.exists():
                raise FileExistsError('Refusing to overwrite sealed expected.json')
            expected.write_bytes(encoded(actual))
        else:
            assert expected.read_bytes() == encoded(actual), 'Fresh original C/QEMU outputs differ byte-for-byte from cex/expected.json'
        (run / 'results.json').write_bytes(encoded(actual))
        differences = []
        b = {r['id']: r for r in map(json.loads, results['B-O2-q7-v128-tafalse'].splitlines())}
        for d in ds:
            name = d['id']
            if a[name]['bits'] != b[name]['bits']:
                differences.append(dict(id=name, kind=d['kind'], A=a[name]['bits'], B=b[name]['bits']))
        status.update(execution_gate_passed=True, configurations=len(configs), differences=differences,
                      expected_sha256=sha(expected), expected_bytes_match=True,
                      standalone_exit_code=3,
                      binary_sha256={'%s-%s' % k: sha(v) for k, v in exes.items()})
        return status
    except BaseException as e:
        status['error'] = repr(e)
        status['standalone_exit_code'] = 1
        raise
    finally:
        status['commands'].sort(key=lambda d: d['label'])
        status['finished_utc'] = datetime.now(timezone.utc).isoformat()
        save()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=32)
    parser.add_argument('--run-dir', type=Path, required=True)
    parser.add_argument('--record-expected', action='store_true')
    args = parser.parse_args()
    try:
        result = run_gate(args.run_dir, args.jobs, args.record_expected)
        print('Execution gate passed: %d cases x %d configurations; %d differing cases. Whole proof incomplete -> rc=3.' %
              (result['case_count'], result['configurations'], len(result['differences'])))
    except Exception as e:
        print('FAILED:', str(e))
        raise SystemExit(1)
    raise SystemExit(3)
