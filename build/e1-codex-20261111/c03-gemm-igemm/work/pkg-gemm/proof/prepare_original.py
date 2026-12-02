#!/usr/bin/env python3
"""Lower original A/Bopt with v1.21 and replay the two user-signed QCP patches."""
import argparse
import collections
import concurrent.futures as cf
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--run-dir', type=Path, required=True)
    ap.add_argument('--jobs', type=int, default=32)
    args = ap.parse_args()
    assert args.jobs == 32
    rd = args.run_dir.resolve()
    rd.mkdir(parents=True, exist_ok=False)
    lib = PKG / 'vendor/intrinsics-v1.6.6'
    environment = json.loads((PKG / 'environment.json').read_text())
    command_env = dict(os.environ, RVV_PTR_LOWER_REPO=environment['toolchain_root'])
    tool = PKG / 'tools/rvv_ptr_lower/rvv_ptr_lower.py'
    ledger = json.loads((PKG / 'ledger.json').read_text())
    state = dict(jobs=32, rc=1, partial=True, formal_complete=False,
                 scope='original-source lowering and name coverage only; no body proof',
                 manual_patch_applied=True, manual_patch_unsigned=False,
                 semantic_repairs_applied=False, commands=[], kernels={})
    start = time.monotonic()

    def command(cmd, label):
        tick = time.monotonic()
        result = subprocess.run(['/usr/bin/timeout', '--kill-after=10', '180', *cmd],
                                capture_output=True, text=True, timeout=210, env=command_env)
        (rd / (label + '.stdout')).write_text(result.stdout)
        (rd / (label + '.stderr')).write_text(result.stderr)
        state['commands'].append(dict(argv=['/usr/bin/timeout', '--kill-after=10', '180', *cmd],
                                      env={'RVV_PTR_LOWER_REPO': environment['toolchain_root']},
                                      rc=result.returncode, seconds=time.monotonic() - tick, log=label))
        assert result.returncode == 0, label

    def prepare(task):
        kernel, side = task
        label = kernel + '.' + side
        dest = rd / label
        dest.mkdir()
        src = PKG / 'impl' / (label + '.c')
        if side == 'A-neon':
            prelude = (PKG / 'proof/lib/neon_prelude.txt').read_text()
            (dest / 'input.c').write_text('#include "' + str(lib / 'neon/neon_types.h') + '"\n' +
                                        prelude + '\n#include "' + str(src) + '"\n')
            source = dest / 'unit.i'
            command(['gcc', '-E', '-P', '-CC', '-nostdinc', str(dest / 'input.c'), '-o', str(source)], label + '-cpp')
            command([sys.executable, str(tool), str(source), '--isa', 'neon', '--preprocessed',
                     '--entry', 'test_neon', '--config', str(tool.parent / 'config-neon-xc.json'),
                     '--out-dir', str(dest / 'lowered')], label + '-lower')
            output = dest / 'lowered/unit.normalized.c'
            logfile = dest / 'lowered/unit.lowering.json'
            headers = [lib / 'neon/neon_contracts.h']
            pattern = r'\b(qcpo_\w+|qcp_copy_\w+)\s*\('
        else:
            command([sys.executable, str(tool), str(src), '--entry', 'test_rvv',
                     '--config', str(tool.parent / 'config.json'), '--out-dir', str(dest / 'lowered')], label + '-lower')
            output = dest / 'lowered' / (label + '.lowered.c')
            logfile = dest / 'lowered' / (label + '.lowering.json')
            headers = [lib / f'rvv/rvv_contracts_vlen{v}.h' for v in (128, 256, 512)]
            pattern = r'\b(qcp_p_\w+|__riscv_vsetvl\w*)\s*\('
        log = json.loads(logfile.read_text())
        assert not log['rejections']
        used = set(re.findall(pattern, output.read_text()))
        assert used
        coverage = {}
        for header in headers:
            declared = set(re.findall(pattern, header.read_text()))
            assert used <= declared, sorted(used - declared)
            coverage[header.name] = dict(sha256=sha(header), calls=sorted(used))
        patch_identity = None
        qcp_output = output
        if side == 'A-neon':
            key = 'gemm' if kernel == 'f32-gemm-minmax' else 'igemm'
            entry = next(e for e in ledger['manual_rewrites'] if e['kernel'] == key)
            assert entry['signed_date'] == '2026-11-12' and not entry['manual_patch_unsigned']
            patch = PKG / entry['patch']
            assert sha(patch) == entry['sha256'] and sha(output) == entry['base_sha256']
            patched_dir = dest / 'approved'
            patched_dir.mkdir()
            qcp_output = patched_dir / 'unit.normalized.c'
            shutil.copyfile(output, qcp_output)
            command(['/usr/bin/patch', '--batch', '--fuzz=0', '-p1', '-d', str(patched_dir),
                     '-i', str(patch)], label + '-signed-patch')
            assert sha(qcp_output) == entry['patched_sha256']
            indent = '    ' if key == 'gemm' else '      '
            assert qcp_output.read_text().replace(indent + 'k = k;\n', '', 1) == output.read_text()
            patch_identity = entry
        return label, dict(source_sha256=sha(src), lowered_sha256=sha(output),
                           output=str(output.relative_to(rd)), coverage=coverage,
                           qcp_output=str(qcp_output.relative_to(rd)), signed_patch=patch_identity,
                           rewrites=len(log['rewrites']),
                           rule_counts=dict(collections.Counter(r['rule'] for r in log['rewrites'])))

    try:
        tasks = [(k, s) for k in ('f32-gemm-minmax', 'f32-igemm-minmax') for s in ('A-neon', 'Bopt-rvv')]
        with cf.ThreadPoolExecutor(max_workers=32) as pool:
            state['kernels'] = dict(pool.map(prepare, tasks))
        state['rc'] = 0
        print('PASS preparation: four original kernels, v1.21, v1.6.6 coverage at three VLEN')
    except Exception as exc:
        state['error'] = repr(exc)
        print(repr(exc), file=sys.stderr)
    finally:
        state['seconds'] = time.monotonic() - start
        (rd / 'status.json').write_text(json.dumps(state, indent=2) + '\n')
    return state['rc']


if __name__ == '__main__':
    sys.exit(main())
