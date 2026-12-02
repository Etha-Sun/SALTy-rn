"""Kernel-level differential test of the ORIGINAL x8 kernels (impl/, byte-identical to the frozen sources), used by gate g11.
SSE2 source: gcc native (-O0, -O2).  RVV target: zig cc riscv64 (-O0, -O2) under qemu-riscv64-static at VLEN 128/256/512 (QEMU is only driven
from this script).  Both are built from the same harness dtx.c with the XNNPACK headers at the pinned commit.

domain : the per-case lines must be identical between the SSE2 source and every RVV run (digest of the bytes outputs_related compares),
         and every case must satisfy the scalar-transpose oracle and the guard check.
edge   : the cases outside the domain of spec.c that the kernel asserts do not exclude (block_width = 0): the recorded original result is
         that the two kernels are NOT equivalent there (the C-022 inequivalence is reproduced on the original sources)."""
import hashlib
import os
import subprocess
from pathlib import Path

XSRC, RSRC = 'x8-transposec-16x16-reuse-mov-sse2.c', 'x8-transposec-vlx4-rvv.c'
XSYM, RSYM = 'xnn_x8_transposec_ukernel__16x16_reuse_mov_sse2', 'xnn_x8_transposec_ukernel__vlx4_rvv'
TOOLS = Path('/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools')
XNN = Path('/srv/home/yuechunsun/tools/lean/benchmark/XNNPACK')
VLENS = (128, 256, 512)


def _run(cmd, log, timeout=3600, env=None):
    r = subprocess.run([str(c) for c in cmd], capture_output=True, text=True, timeout=timeout, env=env)
    Path(log).write_text('$ ' + ' '.join(str(c) for c in cmd) + '\n' + r.stdout[-200000:] + r.stderr[-20000:] + '\n[rc=%d]\n' % r.returncode)
    return r


def build_and_run(pkg, out):
    """returns {'domain': {name: [lines]}, 'edge': {name: [lines]}, 'builds': [...]}"""
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / 'zig-g'), ZIG_LOCAL_CACHE_DIR=str(out / 'zig-l'))
    inc = ['-I' + str(XNN), '-I' + str(XNN / 'include')]
    harness = pkg / 'proof/x8/difftest/dtx8.c'
    res = {'domain': {}, 'edge': {}, 'builds': []}
    for opt in ('-O0', '-O2'):
        x = out / ('sse2' + opt)
        r = _run(['gcc', opt, '-msse2', '-DKERN=' + XSYM] + inc + [pkg / 'impl' / XSRC, harness, '-o', x], out / ('build_sse2%s.log' % opt))
        assert r.returncode == 0, 'build failed: sse2 ' + r.stderr[-600:]
        res['builds'].append('gcc %s -msse2 impl/%s + dtx.c' % (opt, XSRC))
        for mode in ('domain', 'edge'):
            r = _run([x, mode], out / ('run_sse2%s_%s.log' % (opt, mode)))
            assert r.returncode == 0, 'sse2 run failed (%s %s): %s' % (opt, mode, r.stderr[-300:])
            res[mode]['sse2' + opt] = r.stdout.splitlines()
        e = out / ('rvv' + opt)
        r = _run([TOOLS / 'ziglang/zig', 'cc', '-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v', opt, '-static', '-DKERN=' + RSYM] + inc +
                 [pkg / 'impl' / RSRC, harness, '-o', e], out / ('build_rvv%s.log' % opt), env=env)
        assert r.returncode == 0, 'build failed: rvv ' + r.stderr[-600:]
        res['builds'].append('zig cc -target riscv64-linux-musl -mcpu=baseline_rv64+v %s impl/%s + dtx.c' % (opt, RSRC))
        for v in VLENS:
            for mode in ('domain', 'edge'):
                # QEMU 7.2 user mode occasionally dies with SIGSEGV on a loaded machine (the same binary and arguments pass when repeated, and agree with
                # QEMU 11.1.3); a SIGSEGV is retried (at most 4 attempts, each counted in res['qemu_sigsegv_retries']); any other failure, or four failures, is final
                for attempt in range(4):
                    r = _run([TOOLS / 'qemu-riscv64-static', '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v, e, mode], out / ('run_rvv%s_v%d_%s.log' % (opt, v, mode)))
                    if r.returncode != -11:
                        break
                    res.setdefault('qemu_sigsegv_retries', []).append('rvv%s_v%d_%s attempt %d' % (opt, v, mode, attempt + 1))
                assert r.returncode == 0, 'rvv run failed (%s VLEN %d %s): %s' % (opt, v, mode, r.stderr[-300:])
                res[mode]['rvv%s_v%d' % (opt, v)] = r.stdout.splitlines()
    return res


def check(res):
    """returns (summary dict, list of error strings)"""
    errors = []
    dom = res['domain']
    ref = dom['sse2-O0']
    n = len(ref)
    if n < 10000:
        errors.append('only %d domain cases' % n)
    bad = [l for l in ref if 'oracle=1 guard=1' not in l]
    if bad:
        errors.append('SSE2 -O0 violates the oracle/guard check: %s' % bad[:3])
    for k, lines in dom.items():
        if lines != ref:
            diff = [(a, b) for a, b in zip(ref, lines) if a != b][:2]
            errors.append('domain output of %s differs from SSE2 -O0 (%d vs %d lines): %s' % (k, len(lines), n, diff))
    # edge: record the original result; the kernels must NOT agree on block_width = 0 (the C-022 inequivalence)
    edge = res['edge']
    summary = {'domain_cases': n, 'domain_runs': sorted(dom), 'domain_digest': hashlib.sha256('\n'.join(ref).encode()).hexdigest()}
    diffs = []
    for k, lines in edge.items():
        if k.startswith('sse2'):
            continue
        base = edge['sse2' + k[3:k.index('_v')]]
        d = [(a, b) for a, b in zip(base, lines) if a != b]
        diffs.append((k, len(d), d[:1]))
    summary['edge_cases'] = len(edge['sse2-O0'])
    summary['edge_differences'] = {k: n_ for k, n_, _ in diffs}
    if not all(n_ > 0 for _, n_, _ in diffs):
        errors.append('the original kernels agree on every block_width = 0 case of some run: %s' % diffs)
    summary['edge_example'] = next((d[0] for _, _, d in diffs if d), None)
    return summary, errors
