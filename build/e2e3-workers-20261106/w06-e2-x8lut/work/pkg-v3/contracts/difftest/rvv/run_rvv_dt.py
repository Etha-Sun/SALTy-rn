#!/usr/bin/env python3
"""Run contracts/difftest/rvv/rvv_dt.c under QEMU (VLEN 128/256/512) and check every observation against the
named Coq definitions of contracts/rvv.h (lut_list, vsetvl_rel, sublist) by Coq proofs of ground equalities.
usage: run_rvv_dt.py <out-dir>      (run under .local/qcp/env-exec.sh)
Writes <out-dir>/results.txt (case counts and result)."""
import json
import os
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PKG = HERE.parents[2]
TOOLS = None
for p in PKG.parents:
    if (p / 'research/sol-pipeline-comparison-20261030/tools/qemu-riscv64-static').is_file():
        TOOLS = p / 'research/sol-pipeline-comparison-20261030/tools'
assert TOOLS, 'tools dir not found'
out = Path(sys.argv[1]).resolve()
out.mkdir(parents=True, exist_ok=True)
env = dict(os.environ, ZIG_GLOBAL_CACHE_DIR=str(out / 'zig-g'), ZIG_LOCAL_CACHE_DIR=str(out / 'zig-l'))
elf = out / 'rvv_dt.elf'
subprocess.run([str(TOOLS / 'ziglang/zig'), 'cc', '-target', 'riscv64-linux-musl', '-mcpu=baseline_rv64+v', '-O1', '-static',
                str(HERE / 'rvv_dt.c'), '-o', str(elf)], check=True, env=env, capture_output=True)
cfg = json.loads(Path(os.environ['QCP_COQ_FLAGS']).read_text())
flags = cfg['flags'][2:]
spec_dir = out / 'LutSpec'
spec_dir.mkdir(exist_ok=True)
(spec_dir / 'LutSpec.v').write_bytes((PKG / 'proof/bridge/LutSpec.v').read_bytes())
subprocess.run(['coqc', *flags, '-Q', str(spec_dir), 'LutSpec', str(spec_dir / 'LutSpec.v')], check=True, cwd=spec_dir)


def lst(h):
    return '[' + '; '.join(str(int(h[i:i + 2], 16)) for i in range(0, len(h), 2)) + ']'


results = []
for vlen in (128, 256, 512):
    run = subprocess.run([str(TOOLS / 'qemu-riscv64-static'), '-cpu', 'rv64,v=true,vlen=%d,vext_spec=v1.0' % vlen, str(elf)],
                         capture_output=True, text=True, check=True)
    lines = run.stdout.splitlines()
    assert lines[0] == 'VLMAX %d' % vlen, lines[0]
    v = ['From Coq Require Import ZArith List Lia.', 'From AUXLib Require Import ListLib.', 'From LutSpec Require Import LutSpec.',
         'Import ListNotations.', 'Open Scope Z_scope.']
    counts = {'V': 0, 'G': 0, 'L': 0, 'S': 0}
    for line in lines[1:]:
        t = line.split()
        k = t[0]
        i = sum(counts.values())
        counts[k] += 1
        if k == 'V':
            v.append('Example c%d : vsetvl_rel %d %s %s. Proof. unfold vsetvl_rel; lia. Qed.' % (i, vlen, t[1], t[2]))
        elif k == 'G':
            vl = int(t[1])
            v.append('Example c%d : lut_list %s (sublist 0 %d %s) = %s. Proof. vm_compute. reflexivity. Qed.'
                     % (i, lst(t[2]), vl, lst(t[3]), lst(t[4])))
        elif k == 'L':
            vl = int(t[1])
            v.append('Example c%d : sublist 0 %d %s = %s. Proof. vm_compute. reflexivity. Qed.' % (i, vl, lst(t[2]), lst(t[3])))
        else:
            vl = int(t[1])
            mem = bytes.fromhex(t[2])
            got = bytes.fromhex(t[3])
            assert got[:vl] == mem[:vl] and set(got[vl:]) <= {0xAA}, 'vse8 mismatch at vl=%d' % vl
            v.append('Example c%d : sublist 0 %d %s = %s. Proof. vm_compute. reflexivity. Qed.' % (i, vl, lst(t[2]), lst(t[3][:2 * vl])))
    path = out / ('cases_vlen%d.v' % vlen)
    path.write_text('\n'.join(v) + '\n')
    r = subprocess.run(['coqc', *flags, '-Q', str(spec_dir), 'LutSpec', str(path)], capture_output=True, text=True, cwd=out)
    assert r.returncode == 0, r.stdout[-2000:] + r.stderr[-2000:]
    results.append('VLEN %d: vsetvl_rel %d, vluxei8 vs lut_list %d, vle8 vs sublist %d, vse8 vs sublist %d (tail bytes untouched): all OK'
                   % (vlen, counts['V'], counts['G'], counts['L'], counts['S']))
(out / 'results.txt').write_text('\n'.join(results) + '\n')
print('\n'.join(results))
