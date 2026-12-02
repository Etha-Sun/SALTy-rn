#!/usr/bin/env python3
"""Development: (re)write pkgs/<k>/ledger.json and pkgs/<k>/proof/check.py for the five packages.  usage: mkledger.py [kernel ...]
Run again after any change of a pinned shared file (lib/**, tools-vendor) -- the ledger records their sha256."""
import json
import os
import sys

WORK = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, WORK + '/lib/engine')
import gates
from kdef import K

REPO = '/srv/home/yuechunsun/tools/lean'
TOOL = WORK + '/tools-vendor/root/tools/rvv_ptr_lower'

SHARED = ['lib/assumptions-allowlist.txt', 'lib/cex/harness.c', 'lib/cex/stub-include/pthreadpool.h',
          'lib/contracts/neon/decls.h', 'lib/contracts/neon/frontend.h',
          'lib/contracts/rvv/decls.h.in', 'lib/contracts/rvv/frontend.h.in', 'lib/contracts/rvv/Model.v.in',
          'lib/coq/Vspec.v', 'lib/coq/NeonModel.v', 'lib/coq/NeonLanes.v', 'lib/coq/RvvLanes.v',
          'lib/difftest/neon_dt.c', 'lib/difftest/rvv_dt.c']
SHARED += sorted('lib/strategies/' + f for f in os.listdir(WORK + '/lib/strategies'))
ENGINE = sorted('lib/engine/' + f for f in os.listdir(WORK + '/lib/engine') if f.endswith('.py'))
CONTRACT_LIBS = {
    'neon': ['lib/contracts/neon/decls.h', 'lib/contracts/neon/frontend.h', 'lib/coq/NeonModel.v', 'lib/coq/NeonLanes.v', 'lib/coq/Vspec.v'],
    'rvv': ['lib/contracts/rvv/decls.h.in', 'lib/contracts/rvv/frontend.h.in', 'lib/contracts/rvv/Model.v.in', 'lib/coq/RvvLanes.v', 'lib/coq/Vspec.v'],
}


def entry(path):
    return {'path': path, 'sha256': gates.sha_file(os.path.join(WORK, path))}


CHECK_PY = '''#!/usr/bin/env python3
"""Sole final entry of this package:  python3 proof/check.py --jobs 32 --run-dir <empty dir>
The gate engine is shared by the five s8/u8 rmin/rmax/rminmax packages (work/lib/engine/check_engine.py)."""
import sys
from pathlib import Path

here = Path(__file__).resolve()
for parent in here.parents:
    if (parent / 'lib/engine/check_engine.py').is_file():
        sys.path.insert(0, str(parent / 'lib/engine'))
        break
else:
    sys.exit('cannot find lib/engine/check_engine.py above ' + str(here))
import check_engine
check_engine.run(here)
'''


def make(key):
    k = K(key)
    pkg = f'{WORK}/pkgs/{key}'
    t = k.t
    fam = 's8-rminmax' if t == 's8' else 'u8-rminmax'
    srcs = {}
    for rel, orig in [(k.neon_src, f'benchmark/XNNPACK/src/{t}-rminmax/gen/{os.path.basename(k.neon_src)}'),
                      (k.rvv_src, f'benchmark/XNNPACK/src/{t}-rminmax/gen/{os.path.basename(k.rvv_src)}'),
                      (k.neon_hdr, f'benchmark/XNNPACK/src/xnnpack/simd/{t}-neon.h')]:
        sha = gates.sha_file(f'{pkg}/{rel}')
        assert sha == gates.sha_file(f'{REPO}/{orig}'), 'impl differs from XNNPACK: ' + rel
        srcs[rel] = {'path': rel, 'sha256': sha, 'origin_path': orig, 'origin': orig + ' @ 867d5a34 (byte-identical)'}
    srcs[k.tu_src] = {'path': k.tu_src, 'sha256': gates.sha_file(f'{pkg}/{k.tu_src}'),
                      'origin': 'V-006-style variant: B with the tail-agnostic accumulator update replaced by the tail-undisturbed '
                                '`__riscv_v{min,max}[u]_vv_<t>m8_tu(acc, acc, vinput, vl)`; check.py verifies impl + b_tu.patch = variant'}
    srcs['variants/b_tu.patch'] = {'path': 'variants/b_tu.patch', 'sha256': gates.sha_file(f'{pkg}/variants/b_tu.patch'),
                                   'origin': 'the patch defining the _tu variant'}
    ledger = {
        'package': f'{key}-neon-u32-acc2-vs-rvv-u8v',
        'schema': 'vekto-package-v2',
        'key': key,
        'kernel': f'XNNPACK {key}: A = {os.path.basename(k.neon_src)} (AArch64 NEON), B = {os.path.basename(k.rvv_src)} (RISC-V RVV); benchmark/XNNPACK @ 867d5a34',
        'sources': srcs,
        'libraries': {'files': [entry(p) for p in SHARED + ENGINE],
                      'note': 'shared by the five packages of this family (work/lib); contract libraries per ISA are listed in intrinsic_contract_libraries'},
        'trees': {'tools-vendor': {'path': 'tools-vendor/root/tools', 'tree_sha256': gates.tree_sha(WORK + '/tools-vendor/root/tools'),
                                   'origin': 'rvv_ptr_lower 1.14.0 vendored verbatim from repository tools/rvv_ptr_lower; the config paths resolve against the repository root'}},
        'tool': {'rvv_ptr_lower_sha256': gates.sha_file(TOOL + '/rvv_ptr_lower.py'), 'config_json_sha256': gates.sha_file(TOOL + '/config.json'), 'version': 'rvv_ptr_lower 1.14.0 (repository tools/rvv_ptr_lower, merged v1.14.0; TOOLS-114-READY.md sha256 6c77a19e...)'},
        'lowering': [
            {'name': 'neon', 'input': k.neon_src, 'isa': 'neon', 'lowered_dir': 'proof/lowered/neon'},
            {'name': 'rvv-orig', 'input': k.rvv_src, 'isa': 'rvv', 'lowered_dir': 'proof/lowered/rvv-orig'},
            {'name': 'rvv-tu', 'input': k.tu_src, 'isa': 'rvv', 'lowered_dir': 'proof/lowered/rvv-tu'},
        ],
        'environment_premises': {
            'RVV': 'frm = RNE (irrelevant: integer-only kernel); RVV 1.0 vsetvl non-deterministic three-section model; tail lanes arbitrary; VLEN checked: 128, 256, 512 with LMUL = 8 for e8 (VLMAX = VLEN lanes)',
            'NEON': 'AArch64; FPCR.RMode = RN, FPCR.FZ = 0 (not used: integer-only kernel); little-endian',
            'x86': 'not used',
            'HVX': 'not used',
        },
        'conditions': [],
        'conditions_note': 'No condition beyond the original input domain was added. Input domain of spec.c::equivalent: 0 < n <= INT64_MAX, the n input bytes readable, '
                           'the writable output cell(s) of both kernels hold the same initial value(s) (the reduction accumulates onto the output); every int8/uint8 value allowed for input and initial values.',
        'program_variants': {
            'V-006-tu': {
                'what': 'B_fixed = B with the tail-agnostic accumulator update replaced by the tail-undisturbed `_tu` intrinsic with vd == vs2',
                'why': 'Original B is NOT equivalent to A (XN-003 family): the accumulator is updated with a tail-agnostic vmin/vmax; the final reduction covers vlmax lanes (= vl of the first chunk), '
                       'but a later shorter chunk (batch = k*VLMAX + r, 0 < r < VLMAX) makes lanes [r, vlmax) tail elements, which RVV 1.0 allows to be all-ones. '
                       'The original conclusion A != B stays (gate original_counterexample, QEMU rvv_ta_all_1s=true, VLEN 128/256/512); the Coq proof is for the _tu variant only.',
                'status': 'needs supervisor review (L1)',
            }
        },
        'observation': 'spec/observation.v: outputs_related x y := x = y (int8/uint8 values as Z; integer-exact).',
        'rule_requests': {
            'R23': 'NEON: `*input++` as an expression statement / initializer: handled by rvv_ptr_lower 1.14.0 (`input += 1;` form) -- no manual rewrite; no new rule needed.',
        },
        'limits': [
            'Original B is NOT equivalent to A (gate original_counterexample); the Coq proofs are A == B_fixed (the _tu variant) at VLEN 128/256/512.',
            'Partial correctness (QCP VC soundness), no termination theorem.',
            'Intrinsics need no C bodies: their contracts are the trusted ISA model (one shared library per ISA), validated by differential tests against the real instructions (evidence, not proof).',
            'RVV contracts quantify the tail lanes existentially (RVV 1.0 tail-agnostic nondeterminism; defined lanes are functional); vsetvl is the relation vsetvl_rel (three-section model). Flagged for supervisor review.',
            'The _tu contract requires vd == vs2; the kernel calls it only in that form.',
            'QCP / Coq / AUXLib / SimpleC libraries are reused as installed (allowlisted axioms in lib/assumptions-allowlist.txt).',
        ],
        'tools': {'qcp': '2.1.4', 'coq': '8.20.1', 'qcp_flags': 'qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info'},
        'witness': {'file': 'proof/witness/NonEmpty.v',
                    'statement': 'generated by lib/engine/gates.py from the hypotheses of the QCP goal equivalent_safety_wit_1 (= the Require of spec.c::equivalent)',
                    'instance': 'n = 2, input at 1000, out_neon = 2000, out_rvv = 3000 (see proof/witness/NonEmpty.v)'},
        'intrinsic_contract_libraries': {
            'policy': 'user decision 11-07: intrinsics need no C body and no body proof; one shared contract library per ISA; functional contracts; every named Coq function is difftested against the real instruction (gate intrinsic_difftest)',
            'neon': {'isa': 'AArch64 NEON (qemu-aarch64-static)', 'files': [entry(p) for p in CONTRACT_LIBS['neon']]},
            'rvv': {'isa': 'RISC-V RVV 1.0 (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>,vext_spec=v1.0), VLEN 128/256/512', 'files': [entry(p) for p in CONTRACT_LIBS['rvv']]},
            'difftest_harness': [entry('lib/difftest/neon_dt.c'), entry('lib/difftest/rvv_dt.c'), entry('lib/engine/difftest.py')],
        },
    }
    os.makedirs(pkg + '/proof', exist_ok=True)
    with open(pkg + '/ledger.json', 'w') as f:
        json.dump(ledger, f, indent=1)
        f.write('\n')
    with open(pkg + '/proof/check.py', 'w') as f:
        f.write(CHECK_PY)
    os.chmod(pkg + '/proof/check.py', 0o755)
    print('wrote', key)


for key in sys.argv[1:] or ['s8-rmin', 's8-rminmax', 'u8-rmin', 'u8-rmax', 'u8-rminmax']:
    make(key)
