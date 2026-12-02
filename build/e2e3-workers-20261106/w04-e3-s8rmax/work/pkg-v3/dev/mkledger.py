#!/usr/bin/env python3
"""Dev helper: (re)write ledger.json with current hashes. Run from the package root."""
import json
import sys
from pathlib import Path

sys.path.insert(0, 'proof/lib')
import gates  # noqa: E402

P = Path('.')


def src(path, origin):
    return {'path': path, 'sha256': gates.sha_file(P / path), 'origin': origin}


ledger = {
    'package': 's8-rmax-neon-u32-acc2-vs-rvv-u8v',
    'schema': 'vekto-package-v2',
    'kernel': 'XNNPACK s8-rmax: A = s8-rmax-neon-u32-acc2.c (AArch64 NEON), B = s8-rmax-rvv-u8v.c (RISC-V RVV); benchmark/XNNPACK @ 867d5a34',
    'sources': {
        'impl/s8-rmax-neon-u32-acc2.c': src('impl/s8-rmax-neon-u32-acc2.c', 'benchmark/XNNPACK/src/s8-rminmax/gen/s8-rmax-neon-u32-acc2.c (A)'),
        'impl/s8-neon.h': src('impl/s8-neon.h', 'benchmark/XNNPACK/src/xnnpack/simd/s8-neon.h (header used by A)'),
        'impl/s8-rmax-rvv-u8v.c': src('impl/s8-rmax-rvv-u8v.c', 'benchmark/XNNPACK/src/s8-rminmax/gen/s8-rmax-rvv-u8v.c (B)'),
        'variants/s8-rmax-rvv-u8v.fixed.c': src('variants/s8-rmax-rvv-u8v.fixed.c',
                                                'variant V-006: B with `vmax = __riscv_vmax(vmax, vinput, vl)` replaced by `__riscv_vmax_vv_i8m8_tu(vmax, vmax, vinput, vl)`; check.py verifies impl + b_fixed.patch = variant'),
        'variants/b_fixed.patch': src('variants/b_fixed.patch', 'the one-line patch defining V-006'),
    },
    'trees': {
        'shim': {'path': 'shim', 'tree_sha256': gates.tree_sha(P / 'shim'),
                 'origin': 'intrinsic-contract templates (RVV, instantiated per VLEN through @N@/@N8@) and NEON model headers; the contracts are the trusted ISA model'},
        'tools-vendor': {'path': 'tools-vendor/root/tools', 'tree_sha256': gates.tree_sha(P / 'tools-vendor/root/tools'),
                         'origin': 'rvv_ptr_lower v1.14.0 vendored verbatim from repository tools/rvv_ptr_lower (rvv_ptr_lower.py, config.json, stub-include); tools-vendor/root/{research,benchmark,third_party,build} are symlinks to the repository so the tool finds clang and XNNPACK'},
    },
    'tool': {'rvv_ptr_lower_sha256': gates.sha_file(P / 'tools-vendor/root/tools/rvv_ptr_lower/rvv_ptr_lower.py'),
             'version': 'rvv_ptr_lower 1.14.0 (repository tools/rvv_ptr_lower, supervisor notice TOOLS-114-READY 2026-11-09; rvv_ptr_lower.py sha256 6c77a19e...fedd3; the vendored copy is byte-identical; against v1.6 the three lowered outputs differ only in the version string)'},
    'lowering': [
        {'name': 'rvv-orig', 'input': 'impl/s8-rmax-rvv-u8v.c', 'isa': 'rvv', 'lowered_dir': 'proof/lowered/rvv-orig'},
        {'name': 'rvv-fixed', 'input': 'variants/s8-rmax-rvv-u8v.fixed.c', 'isa': 'rvv', 'lowered_dir': 'proof/lowered/rvv-fixed'},
        {'name': 'neon', 'input': 'impl/s8-rmax-neon-u32-acc2.c', 'isa': 'neon', 'lowered_dir': 'proof/lowered/neon'},
    ],
}
ledger.update(json.load(open('dev/ledger_static.json')))
lib = ledger['intrinsic_contract_libraries']
for isa in ('neon', 'rvv'):
    lib[isa]['files'] = [{'path': f, 'sha256': gates.sha_file(P / f)} for f in lib[isa]['files']]
lib['difftest_harness'] = [{'path': f, 'sha256': gates.sha_file(P / f)} for f in lib['difftest_harness']]
json.dump(ledger, open('ledger.json', 'w'), indent=1)
open('ledger.json', 'a').write('\n')
