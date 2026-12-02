#!/usr/bin/env python3
"""Finite raw-u32 comparison of original A, original Bopt and tool-lowered Bopt.
The per-side indexed oracle preserves the known differences; equality is also
checked on even NC and on zero-initialized output. No output slot is ignored.
"""
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import resource
import struct
import subprocess
import time

PKG = Path(__file__).resolve().parents[1]
ROOT = Path('/srv/home/yuechunsun/tools/lean')
T = ROOT / 'research/sol-pipeline-comparison-20261030/tools'


def cases():
    for g in (1, 2, 3):
        for nc in (1, 2, 3, 4, 5, 8, 9):
            for kc in (1, 2, 3, 7, 8, 9, 16, 17, 32, 33):
                for eb in (0, 1, 3):
                    for bias in (0, 1):
                        for fill in (0, 0xdeadbeef):
                            yield g, nc, kc, eb, bias, fill


def oracle(case, side):
    g, nc, kc, eb, bias, fill = case
    stride = 2 + 2*kc + eb
    count = g*((nc+1)//2)*stride + 8
    out = [fill]*count
    p = 0
    for group in range(g):
        for ch in range(0, nc, 2):
            pair = ch+1 < nc
            out[p] = (0x3f800000 + group*nc + ch) if bias else 0
            if pair:
                out[p+1] = 0x3f800000 + group*nc + ch+1 if bias else 0
            elif not bias and side == 'neon':
                out[p+1] = 0
            for k in range(kc):
                out[p+2+2*k] = 0x40000000 + (group*nc+ch)*kc+k
                if pair:
                    out[p+3+2*k] = 0x40000000 + (group*nc+ch+1)*kc+k
                elif side == 'rvv':
                    out[p+3+2*k] = 0
            p += stride
    return out


def limit():
    resource.setrlimit(resource.RLIMIT_AS, (32 << 30, 32 << 30))


def execute(cmd, run_dir, name, env=None, stdout=None, timeout=600):
    start = time.monotonic()
    r = subprocess.run(list(map(str, cmd)), cwd=ROOT, env=env,
                       stdout=stdout or subprocess.PIPE, stderr=subprocess.PIPE,
                       timeout=timeout, preexec_fn=limit)
    record = dict(argv=list(map(str, cmd)), cwd=str(ROOT), rc=r.returncode,
                  seconds=round(time.monotonic()-start, 3),
                  timeout_seconds=timeout, memory_limit_bytes=32 << 30)
    (run_dir/(name+'.command.json')).write_text(json.dumps(record, indent=2)+'\n')
    (run_dir/(name+'.stderr')).write_bytes(r.stderr)
    if stdout is None:
        (run_dir/(name+'.stdout')).write_bytes(r.stdout)
    if r.returncode:
        raise RuntimeError(f'{name}: rc={r.returncode}: {r.stderr[-1500:]!r}')
    return record


def run(run_dir, jobs=32):
    run_dir = Path(run_dir).resolve()
    run_dir.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(run_dir/'zig-global'),
               ZIG_LOCAL_CACHE_DIR=str(run_dir/'zig-local'))
    flags = ['-O2', '-ffp-contract=off', '-static', '-I', str(ROOT/'benchmark/XNNPACK')]
    variants = {'neon': ('aarch64-linux-musl', ['-DNEON=1']),
                'neon-lowered': ('aarch64-linux-musl', ['-DNEON_LOWERED=1','-DQCP_XC_ALIASCHECK=1']),
                'rvv': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v']),
                'lowered': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v', '-DLOWERED=1']),
                'fixed': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v', '-DFIXED=1']),
                'fixed-lowered': ('riscv64-linux-musl', ['-mcpu=baseline_rv64+v', '-DFIXED_LOWERED=1'])}
    def build(item):
        name, (target, extra) = item
        return execute([T/'ziglang/zig', 'cc', '-target', target, *extra, *flags,
                        PKG/'difftest/driver.c', '-o', run_dir/name], run_dir,
                       'build-'+name, env=env)
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        build_commands = list(pool.map(build, variants.items()))
    configs = {}
    for ver, suffix in [('72', '-static'), ('11', None)]:
        qa = T/'qemu-aarch64-static' if suffix else T/'qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
        qr = T/'qemu-riscv64-static' if suffix else T/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
        configs['neon-'+ver] = ('neon', [qa, run_dir/'neon'])
        configs['neon-lowered-'+ver] = ('neon', [qa, run_dir/'neon-lowered'])
        for vlen in (128, 256, 512):
            cpu = f'rv64,v=true,vlen={vlen},vext_spec=v1.0'
            for variant in ('rvv', 'lowered', 'fixed', 'fixed-lowered'):
                side = 'neon' if variant.startswith('fixed') else 'rvv'
                configs[f'{variant}-{vlen}-{ver}'] = (side, [qr, '-cpu', cpu, run_dir/variant])
                if ver == '72':
                    configs[f'{variant}-{vlen}-{ver}-ta1'] = (side, [qr, '-cpu', cpu+',rvv_ta_all_1s=true,rvv_ma_all_1s=true', run_dir/variant])
    all_cases = list(cases())
    expected = {}
    for side in ('neon', 'rvv'):
        expected[side] = b''.join(struct.pack('<%dI'%len(o), *o)
                                 for o in (oracle(c, side) for c in all_cases))
    def simulate(item):
        name, (side, cmd) = item
        path = run_dir/(name+'.bin')
        with path.open('wb') as out:
            record = execute(cmd, run_dir, name, stdout=out, timeout=180)
        data = path.read_bytes()
        if data != expected[side]:
            raise RuntimeError(f'{name}: full output differs from indexed {side} oracle')
        return name, dict(oracle=side, cases=len(all_cases), bytes=len(data),
                          sha256=hashlib.sha256(data).hexdigest(), command=record)
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        results = dict(pool.map(simulate, configs.items()))
    differing = sum(oracle(c, 'neon') != oracle(c, 'rvv') for c in all_cases)
    for c in all_cases:
        assert (oracle(c, 'neon') != oracle(c, 'rvv')) == bool(c[1]%2 and c[5])
    examples = []
    for bias in (0, 1):
        c = (1, 1, 1, 0, bias, 0xdeadbeef)
        a, b = oracle(c, 'neon'), oracle(c, 'rvv')
        examples.append(dict(g=1, nc=1, kc=1, extra_bytes=0, bias=bool(bias),
                             initial_word='deadbeef', A=[f'{x:08x}' for x in a[:4]],
                             Bopt=[f'{x:08x}' for x in b[:4]],
                             differing_words=[i for i in range(4) if a[i] != b[i]]))
    result = dict(jobs=jobs, cases_per_config=len(all_cases), configs=results,
                  source_differing_cases=differing,
                  source_equal_cases=len(all_cases)-differing,
                  expected_differences_only=True, examples=examples)
    (run_dir/'result.json').write_text(json.dumps(result, indent=2)+'\n')
    return result
