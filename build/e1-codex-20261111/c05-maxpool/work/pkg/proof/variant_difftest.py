#!/usr/bin/env python3
"""C017 actual bodies of approved A_fixed and original Bopt.
Component success is partial whole-kernel verification and returns 3.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone
import json
import os
from pathlib import Path
import random
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(PKG / 'cex'))
from cases import cases, make_case, protocol
from run import TOOLS, PINS, sha


def corpus():
    ds = [d for d in cases() if d['alias_row'] == -1]
    rng = random.Random(513)
    special = [0, 0x80000000, 0x3f800000, 0x7f800000, 0xff800000, 1, 0x80000001, 0x7f7fffff, 0xff7fffff]
    for i in range(64):
        k = [0,1,2,3,8,9,10,17,18,25][i%10]
        c = [1,3,5,33,65,129][i%6]
        ds.append(make_case('c017_%02d'%i,'c017_stress',k=k,c=c,pixels=1+i%2,
            values=[[rng.choice(special) for _ in range(c)] for _ in range(max(k,1)*(1+i%2))],
            lo=0xff800000,hi=0x7f800000))
    def nn(w):return (int(w,16) & 0x7fffffff)<=0x7f800000
    ds=[d for d in ds if nn(d['min']) and nn(d['max']) and all(nn(w) for row in d['rows'] for w in row)]
    return ds


def run_gate(rd, jobs=32, harness=None, scope='C017_A_fixed_vs_original_Bopt_native_only'):
    rd = Path(rd).resolve()
    assert jobs == 32 and PKG.parent in rd.parents
    assert not rd.exists() or not any(rd.iterdir())
    rd.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(rd / 'zig-global'), ZIG_LOCAL_CACHE_DIR=str(rd / 'zig-local'))
    harness=Path(harness).resolve() if harness else PKG/'proof/native_harness.c'
    s = dict(scope=scope, started_utc=datetime.now(timezone.utc).isoformat(),
             entrypoint_argv=[sys.executable, *sys.argv], jobs=jobs, commands=[], partial=True,
             passed=False, whole_kernel_verified=False, difftest_passed=False, C018=True)

    def execute(label, cmd, stdin=b'', timeout=120):
        start = time.monotonic()
        try:
            p = subprocess.run(list(map(str, cmd)), cwd=PKG, env=env, input=stdin,
                               capture_output=True, timeout=timeout)
            rc, out, err = p.returncode, p.stdout, p.stderr
        except subprocess.TimeoutExpired as e:
            rc, out, err = 124, e.stdout or b'', e.stderr or b''
        (rd / (label + '.stdout')).write_bytes(out)
        (rd / (label + '.stderr')).write_bytes(err)
        s['commands'].append(dict(label=label, argv=list(map(str, cmd)), cwd=str(PKG),
            returncode=rc, timeout_seconds=timeout, seconds=time.monotonic() - start))
        assert rc == 0, '%s rc=%d: %s' % (label, rc, err[-2000:].decode(errors='replace'))
        return out

    try:
        for name, h in PINS.items(): assert sha(PKG / name) == h
        lock = json.loads((PKG / 'cex/tools.json').read_text())['sha256']
        ts = dict(zig=TOOLS / 'ziglang/zig', a7=TOOLS / 'qemu-aarch64-static', r7=TOOLS / 'qemu-riscv64-static',
            a11=TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64', r11=TOOLS / 'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64')
        assert all(sha(p) == lock[n] for n, p in ts.items())
        s['tools'] = {n: dict(path=str(p), sha256=sha(p)) for n, p in ts.items()}
        s['variants'] = {str(p.relative_to(PKG)): sha(p) for p in (PKG / 'variants').iterdir() if p.is_file()}
        s['harness'] = dict(path=str(harness), sha256=sha(harness))
        ds = corpus()
        (rd / 'cases.json').write_text(json.dumps(ds, separators=(',', ':')) + '\n')
        stdin = protocol(ds).encode()
        s['case_count'] = len(ds)
        s['cases_sha256'] = sha(rd / 'cases.json')
        cmds = []
        flags = ['-std=c11', '-O2', '-static', '-fno-fast-math', '-ffp-contract=off']
        for side, target in [('A', 'aarch64-linux-musl'), ('B', 'riscv64-linux-musl')]:
            for opt in ['O0', 'O2']:
                cmd = [ts['zig'], 'cc', '-target', target, *flags, '-' + opt]
                if side == 'B': cmd += ['-mcpu=baseline_rv64+v']
                cmd += ['-DTEST_NEON' if side == 'A' else '-DTEST_RVV', harness, '-o', rd / (side + '-' + opt + '.elf')]
                cmds.append(('compile-' + side + '-' + opt, cmd))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            list(pool.map(lambda t: execute(*t), cmds))
        configs = []
        for opt in ['O0', 'O2']:
            for q in [7, 11]:
                configs.append(('A-%s-q%d' % (opt, q), [ts['a%d' % q], rd / ('A-' + opt + '.elf')]))
                for v in [128, 256, 512]:
                    for ta in ['false', 'true']:
                        cpu = 'rv64,v=true,vlen=%d,elen=64,vext_spec=v1.0,rvv_ta_all_1s=%s' % (v, ta)
                        configs.append(('B-%s-q%d-v%d-ta%s' % (opt, q, v, ta), [ts['r%d' % q], '-cpu', cpu, rd / ('B-' + opt + '.elf')]))
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results = dict(pool.map(lambda t: (t[0], execute(t[0], t[1], stdin)), configs))
        ref = results['A-O2-q7']
        want = [json.loads(line) for line in ref.splitlines()]
        assert len(want) == len(ds)
        mismatches = []
        for key, raw in results.items():
            rows = [json.loads(line) for line in raw.splitlines()]
            assert len(rows) == len(ds), key
            for d, a, b in zip(ds, want, rows):
                assert a['id'] == b['id'] == d['id'] and b['frame_ok'] and b['table_ok'], (key, d['id'])
                if a['bits'] != b['bits']:
                    mismatches.append(dict(configuration=key, case=d['id'], A=a['bits'], B=b['bits']))
        (rd / 'mismatches.json').write_text(json.dumps(mismatches, indent=2) + '\n')
        s['mismatch_count'] = len(mismatches)
        assert not mismatches, str(mismatches[:3])
        s.update(difftest_passed=True, configurations=len(configs), standalone_exit_code=3)
        return s
    except BaseException as e:
        s.update(error=repr(e), standalone_exit_code=1)
        raise
    finally:
        s['commands'].sort(key=lambda d: d['label'])
        s['finished_utc'] = datetime.now(timezone.utc).isoformat()
        (rd / 'status.json').write_text(json.dumps(s, indent=2) + '\n')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs', type=int, default=32)
    ap.add_argument('--run-dir', type=Path, required=True)
    args = ap.parse_args()
    try:
        s = run_gate(args.run_dir, args.jobs)
        print('Variant native gate passed: %d cases x %d configs; whole proof incomplete -> rc=3.' % (s['case_count'], s['configurations']))
    except Exception as e:
        print('FAILED:', str(e))
        raise SystemExit(1)
    raise SystemExit(3)
