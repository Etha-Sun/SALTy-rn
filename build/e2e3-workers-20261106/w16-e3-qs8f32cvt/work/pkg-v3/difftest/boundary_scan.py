#!/usr/bin/env python3
"""Scan zero points to find the exact boundary of NEON-vs-AVX2 agreement (scale = 1.0 and 3.0, all 256 inputs)."""
import json, os, struct, subprocess, sys
sys.argv = [sys.argv[0]]
W = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
BIN = W + "/difftest/bin"
QEMU = "/srv/home/yuechunsun/tools/lean/research/sol-pipeline-comparison-20261030/tools/qemu-aarch64-static"
full = bytes((i - 128) & 0xFF for i in range(256))
zps = list(range(-70000, 70001))
cases = [(zp, s, full) for zp in zps for s in (0x3F800000, 0x40400000)]
path = W + "/difftest/r1/cases_boundary.bin"
with open(path, "wb") as f:
    f.write(struct.pack("<I", len(cases)))
    for zp, s, d in cases:
        f.write(struct.pack("<iII", zp, s, 256)); f.write(d)
def run(b, neon):
    r = subprocess.run(([QEMU] if neon else []) + [BIN + "/" + b, path], capture_output=True, text=True)
    return [l.split()[1:] for l in r.stdout.strip().split("\n")]
A = run("avx2_gcc_O2", False); N = run("neon_zig_O2", True)
bad = sorted({zps[i // 2] for i in range(len(cases)) if A[i] != N[i]})
good = [z for z in zps if z not in set(bad)]
print("agree range:", min(good), max(good), "count", len(good))
print("zps with disagreement inside [-32640,32640]:", [z for z in bad if -32640 <= z <= 32640])
print("first disagreements: ", [z for z in bad if z > 0][:3], [z for z in bad if z < 0][-3:])
print("agree zps outside [-32640,32640]:", [z for z in good if abs(z) > 32640][:10], "n=", len([z for z in good if abs(z) > 32640]))
json.dump({"agree_min": min(good), "agree_max": max(good), "n_scanned": len(zps)}, open(W + "/difftest/r1/boundary.json", "w"))
