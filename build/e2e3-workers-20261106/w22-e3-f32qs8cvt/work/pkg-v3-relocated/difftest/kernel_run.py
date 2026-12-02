#!/usr/bin/env python3
"""Build the two ORIGINAL kernels (impl/, unmodified) with difftest/dt.c and run (scale, zp, input) cases on qemu.
Module use:  build(tmp) ; run_cases(tmp, cases) -> {config: [list of int8 outputs per case]}  (cases = [(scale_bits, zp, [u32 bits])])
Configs: neon (qemu-aarch64 7.2 / 11.1.3), rvv<VLEN> (qemu-riscv64 7.2) for VLEN 128/256/512, rvv<VLEN>_ta1 (rvv_ta_all_1s: every tail
lane all ones), rvv<VLEN>_q11 (qemu 11.1.3).  The 32 bytes after each output must keep the guard value 0x5A (checked)."""
import os, struct, subprocess, sys

HERE = os.path.dirname(os.path.abspath(__file__))
PKG = os.path.dirname(HERE)
ROOT = '/srv/home/yuechunsun/tools/lean'
T = ROOT + '/research/sol-pipeline-comparison-20261030/tools'
ZIG = T + '/ziglang/zig'
QA, QR = T + '/qemu-aarch64-static', T + '/qemu-riscv64-static'
QA11, QR11 = T + '/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64', T + '/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
X = ROOT + '/benchmark/XNNPACK'
SRC = {'neon': 'impl/src/f32-qs8-vcvt/gen/f32-qs8-vcvt-neonv8-u32.c', 'rvv': 'impl/src/f32-qs8-vcvt/gen/f32-qs8-vcvt-rvv-u2v.c'}
KERNEL = {'neon': 'xnn_f32_qs8_vcvt_ukernel__neonv8_u32', 'rvv': 'xnn_f32_qs8_vcvt_ukernel__rvv_u2v'}


def build(tmp, opt='O2'):
    env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=tmp + '/zc', ZIG_LOCAL_CACHE_DIR=tmp + '/zc')
    for k, tgt, extra in (('neon', 'aarch64-linux-musl', []), ('rvv', 'riscv64-linux-musl', ['-mcpu=baseline_rv64+v'])):
        r = subprocess.run([ZIG, 'cc', '-target', tgt] + extra + ['-' + opt, '-ffp-contract=off', '-static', '-I', X, '-I', X + '/include',
                                                                 '-I', os.path.join(PKG, 'tools/rvv_ptr_lower/stub-include'), '-DKERNEL=' + KERNEL[k],
                                                                 os.path.join(PKG, SRC[k]), os.path.join(HERE, 'dt.c'), '-o', tmp + '/' + k, '-lm'],
                           capture_output=True, text=True, env=env)
        if r.returncode:
            raise RuntimeError(r.stderr[-2000:])


def configs(tmp):
    c = {'neon': [QA, tmp + '/neon'], 'neon_q11': [QA11, tmp + '/neon']}
    for v in (128, 256, 512):
        cpu = 'rv64,v=true,vlen=%d,vext_spec=v1.0' % v
        c['rvv%d' % v] = [QR, '-cpu', cpu, tmp + '/rvv']
        c['rvv%d_ta1' % v] = [QR, '-cpu', cpu + ',rvv_ta_all_1s=true,rvv_ma_all_1s=true', tmp + '/rvv']
        c['rvv%d_q11' % v] = [QR11, '-cpu', cpu, tmp + '/rvv']
    return c


def run_cases(tmp, cases):
    inp = tmp + '/cases.in'
    with open(inp, 'wb') as f:
        f.write(struct.pack('<I', len(cases)))
        for sb, zp, xs in cases:
            f.write(struct.pack('<IiI', sb, zp, len(xs)))
            f.write(struct.pack('<%dI' % len(xs), *xs))
    res = {}
    for name, cmd in configs(tmp).items():
        out = tmp + '/cases.%s.out' % name
        for k in range(12):
            r = subprocess.run(cmd[:-1] + [cmd[-1], 'cases', inp, out], capture_output=True)
            if r.returncode == 0:
                break
        else:
            raise RuntimeError('qemu failed 12 times: ' + name)
        data = open(out, 'rb').read()
        pos, outs = 0, []
        for sb, zp, xs in cases:
            n = len(xs)
            blk = data[pos:pos + n + 32]
            pos += n + 32
            assert blk[n:] == b'\x5a' * 32, ('guard bytes overwritten', name)
            outs.append(list(struct.unpack('<%db' % n, blk[:n])))
        assert pos == len(data)
        res[name] = outs
    return res


if __name__ == '__main__':
    import json, tempfile
    tmp = tempfile.mkdtemp(prefix='kr-')
    build(tmp)
    cases = json.load(open(sys.argv[1]))
    print(json.dumps(run_cases(tmp, [(c[0], c[1], c[2]) for c in cases])))
