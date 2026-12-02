#!/usr/bin/env python3
"""Exhaustive single-lane differential: all 2^32 float bit patterns (4096 blocks of 2^20) per (scale, zp, kernel config).
Usage: run_exh.py OUTJSON  [combo-set name]   Writes per-config per-combo block records and a summary comparing A (NEON) vs B (RVV).
"""
import json, os, subprocess, sys, struct, time
from concurrent.futures import ThreadPoolExecutor

HERE = os.path.dirname(os.path.abspath(__file__))
T = '/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools'
QA = T + '/qemu-aarch64-static'
QR = T + '/qemu-riscv64-static'
QR11 = T + '/qemu-11.1.3-dl/x/usr/bin/qemu-riscv64'
QA11 = T + '/qemu-11.1.3-dl/x/usr/bin/qemu-aarch64'
RETRIES = []

def fb(x): return struct.unpack('<I', struct.pack('<f', x))[0]

SETS = {
  # XNNPACK-reachable: scale = 1/s (s positive normal float) -> [2^-128, 2^126]; zp in [-128,127]
  'inctr': [(fb(1.0), 0), (fb(1.0), -128), (fb(1.0), 127), (fb(1/0.0235), 5), (fb(1/127.0), -77),
            (fb(0.5), 100), (fb(128.0), -3), (0x00200000, 17), (0x00000001, 0), (0x7e800000, -128),
            (0x7f7fffff, 127), (fb(1/255.0), 0), (fb(37.0), -100)],
  # outside the XNNPACK contract: zp beyond int8, scale 0/negative/Inf/NaN
  'offctr': [(fb(1.0), 128), (fb(1.0), -129), (fb(1.0), 32767), (fb(1.0), -32768), (fb(1.0), 300),
             (0x00000000, 5), (0x80000000, 5), (fb(-1.0), 5), (0x7f800000, 5), (0xff800000, -5), (0x7fc00000, 5), (fb(0.1), -32768)],
}

CONFIGS = {
  'neon_O2': [QA, 'bin/neon_O2'],
  'rvv128_O2': [QR, '-cpu', 'rv64,v=true,vlen=128,vext_spec=v1.0', 'bin/rvv_O2'],
  'rvv256_O2': [QR, '-cpu', 'rv64,v=true,vlen=256,vext_spec=v1.0', 'bin/rvv_O2'],
  'rvv512_O2': [QR, '-cpu', 'rv64,v=true,vlen=512,vext_spec=v1.0', 'bin/rvv_O2'],
}

def run(job):
    cfg, sb, zp, lo, hi = job
    base = list(CONFIGS[cfg])
    last = None
    for attempt in range(14):
        cmd = base
        if attempt >= 6:
            cmd = [QR11 if c == QR else QA11 if c == QA else c for c in base]
        cmd = cmd + ['exh', hex(sb), str(zp), str(lo), str(hi)]
        r = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
        if r.returncode == 0:
            if attempt: RETRIES.append((job, attempt))
            return job, [tuple(l.split()) for l in r.stdout.splitlines()]
        last = (job, r.returncode, r.stderr[:300])
        time.sleep(2 + attempt * 3)
    raise RuntimeError(last)

def main():
    out = sys.argv[1]
    setname = sys.argv[2]
    combos = SETS[setname]
    cfgs = sys.argv[3].split(',') if len(sys.argv) > 3 else list(CONFIGS)
    step = 64
    jobs = [(c, sb, zp, lo, lo + step) for c in cfgs for (sb, zp) in combos for lo in range(0, 4096, step)]
    res = {}
    with ThreadPoolExecutor(max_workers=96) as ex:
        for job, recs in ex.map(run, jobs):
            cfg, sb, zp, lo, hi = job
            res.setdefault(cfg, {}).setdefault('%08x,%d' % (sb, zp), {})[lo] = recs
    flat = {cfg: {k: [r for lo in sorted(v) for r in v[lo]] for k, v in d.items()} for cfg, d in res.items()}
    json.dump(flat, open(out, 'w'))
    # summary
    summ = []
    for (sb, zp) in combos:
        k = '%08x,%d' % (sb, zp)
        row = {'scale_bits': '%08x' % sb, 'zp': zp}
        for cfg in cfgs:
            recs = flat[cfg][k]
            assert len(recs) == 4096
            row[cfg] = {'nan_model_mismatch': sum(int(r[2]) for r in recs), 'non_nan_model_mismatch': sum(int(r[3]) for r in recs)}
        if 'neon_O2' in cfgs:
            for cfg in cfgs:
                if cfg == 'neon_O2': continue
                diffb = [int(a[0]) for a, b in zip(flat['neon_O2'][k], flat[cfg][k]) if a[1] != b[1]]
                row[cfg]['blocks_differing_from_neon'] = len(diffb)
                row[cfg]['differing_blocks_sample'] = diffb[:12]
        summ.append(row)
    json.dump(summ, open(out.replace('.json', '.summary.json'), 'w'), indent=1)
    json.dump(RETRIES, open(out.replace('.json', '.retries.json'), 'w'))
    print(json.dumps(summ, indent=1))

main()
