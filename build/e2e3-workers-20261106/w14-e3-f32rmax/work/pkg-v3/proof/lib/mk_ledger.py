#!/usr/bin/env python3
"""dev: generate ledger.json (hash-pinned) from the files of the package"""
import hashlib
import json
import re
import sys
from pathlib import Path
W = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(W / 'proof/lib'))
import gates


def sha(p):
    return hashlib.sha256((W / p).read_bytes()).hexdigest()


X = 'src/f32-rminmax/gen/'
sources = {
    'impl/f32-rmax-neon-u16-acc4.c': {'xnnpack': X + 'f32-rmax-neon-u16-acc4.c', 'origin': 'benchmark/XNNPACK/' + X + 'f32-rmax-neon-u16-acc4.c (A)'},
    'impl/f32-rmax-rvv-u8v.c': {'xnnpack': X + 'f32-rmax-rvv-u8v.c', 'origin': 'benchmark/XNNPACK/' + X + 'f32-rmax-rvv-u8v.c (B)'},
    'impl/f32-neon.h': {'xnnpack': 'src/xnnpack/simd/f32-neon.h', 'origin': 'benchmark/XNNPACK/src/xnnpack/simd/f32-neon.h (header of A: xnn_loadu_f32, xnn_max_f32, xnn_set1_f32)'},
}
for k, v in sources.items():
    v['path'] = k
    v['sha256'] = sha(k)
sources = {k: {'path': v['path'], 'sha256': v['sha256'], 'origin': v['origin'], 'xnnpack': v['xnnpack']} for k, v in sources.items()}

comp = (W / 'proof/c/RmaxCmp/comparator.c').read_text()
prim = comp[comp.index('unsigned int qcp_bits32('):]
prim_contract = gates.contract(prim)


def lib(paths):
    return [{'path': p, 'sha256': sha(p)} for p in paths]


tooldir = 'tools-vendor/tools/rvv_ptr_lower'
ledger = {
    'package': 'f32-rmax-neon-u16-acc4-vs-rvv-u8v',
    'schema': 'vekto-package-v2',
    'kernel': 'XNNPACK f32-rmax: A = f32-rmax-neon-u16-acc4.c (AArch64 NEON), B = f32-rmax-rvv-u8v.c (RISC-V RVV 1.0, LMUL 8); benchmark/XNNPACK @ 867d5a34',
    'xnnpack_commit': '867d5a34',
    'sources': sources,
    'trees': {},
    'tool': {
        'rvv_ptr_lower_sha256': sha(tooldir + '/rvv_ptr_lower.py'),
        'config_sha256': sha(tooldir + '/config.json'),
        'config_neon_xc_sha256': sha(tooldir + '/config-neon-xc.json'),
        'scan_goal_sha256': sha('proof/lib/scan_goal.py'),
        'scan_goal_origin': 'build/e2e3-workers-20261106/w18-qcp-byvalue-audit/work/tools/scan_goal.py (supervisor, defect B1), copied verbatim',
        'version': 'rvv_ptr_lower 1.13.0 (copy of repository tools/rvv_ptr_lower: rvv_ptr_lower.py, config.json, config-neon-xc.json, stub-include, README; no symlinks: the tool resolves the toolchain and XNNPACK include paths through RVV_PTR_LOWER_REPO = repository root, which check.py finds by searching the ancestors of the package for tools/rvv_ptr_lower/rvv_ptr_lower.py)',
    },
    'lowering': [
        {'name': 'rvv', 'input': 'impl/f32-rmax-rvv-u8v.c', 'isa': 'rvv', 'lowered_dir': 'proof/lowered/rvv'},
        {'name': 'neon', 'input': 'impl/f32-rmax-neon-u16-acc4.c', 'isa': 'neon', 'lowered_dir': 'proof/lowered/neon',
         'mode': 'shim-preprocessed unit (gcc -E -P -CC -nostdinc -I contracts/neon/include [+ impl/f32-neon.h as src/xnnpack/simd/f32-neon.h]) then rvv_ptr_lower --isa neon --preprocessed --config config-neon-xc.json --entry xnn_f32_rmax_ukernel__neon_u16_acc4 (X-C form, avoids QCP defect B1)'},
    ],
    'environment_premises': {
        'RVV': 'frm = RNE; RVV 1.0 vsetvl non-deterministic three-segment model (vl = avl if avl <= VLMAX; vl in [ceil(avl/2), VLMAX] if VLMAX < avl < 2*VLMAX; vl = VLMAX otherwise), tail lanes arbitrary; VLEN checked: 128, 256, 512 with LMUL = 8, SEW = 32 (VLMAX = VLEN/4 lanes); floats as 32-bit lane bit patterns',
        'NEON': 'AArch64 little-endian; FPCR.RMode = RN (round to nearest even), FPCR.FZ = 0, FPCR.DN = 0 (default NaN off; FMAX returns the quieted input NaN)',
        'x86': 'not used',
        'HVX': 'not used',
    },
    'conditions': [{
        'id': 'C-017',
        'marker': '[VEKTO-C-017]',
        'text': 'no_nan(Init) && no_nan_list(X, batch >> 2): neither the initial maximum nor any input element is a NaN',
        'basis': 'LESSONS L1: neither kernel handles NaN; NEON FMAX propagates a NaN, RVV vfmax/vfredmax return the other operand, so any NaN gives implementation-defined results. XNNPACK test/rminmax.cc:62 uses a std::max reference over inputs and output[0]; inputs/initial values come from DatatypeGenerator<float> (src/xnnpack/buffer.h:973-978), which flushes NaN to 0.',
        'original_result': 'ORIGINAL kernels are NOT equivalent: batch=4, X=[1.0], Init=NaN gives A=NaN, B=1.0 (proof/bridge/Cex/Cex.v: original_kernels_not_equivalent; reproduced on the ORIGINAL kernels at C level by gate original_inequivalence_c_level: proof/lib/cexrun.py, proof/cex/harness.c, 198 cases on qemu-aarch64 (A) and qemu-riscv64 VLEN 128/256/512 x rvv_ta_all_1s false/true (B), results pinned in proof/cex/expected_results.json)',
        'status': 'awaiting user ruling P-NaN (marker kept; original-not-equivalent result stays the main result)',
    }],
    'limits': [
        'Conditional result: the equivalence is proved under [VEKTO-C-017] no-NaN (awaiting ruling P-NaN); this is narrower than the original spec, which has no NaN restriction; the original kernels are not equivalent (NaN).',
        'Both kernel units are the repository tool output (v1.13.0, rules R35/R36 and NEON X-C included) plus annotations only; no manual rewrite.',
        'The NEON side is lowered from a shim-preprocessed translation unit: contracts/neon/include replaces <arm_neon.h>/<stddef.h>/<stdint.h>/<assert.h> and the XNNPACK headers common.h/microparams.h/reduce.h (value-preserving macros: XNN_INLINE = inline, XNN_UNLIKELY(c) = (!!(c)); the xnn_f32_default_params definition is the original one). arm_neon.h declares float32x4_t/float32x2_t as a struct of 32-bit lanes / uint64 and no intrinsic bodies (contracts are in decls.h).',
        'The NEON wrappers xnn_max_f32, xnn_loadu_f32, xnn_set1_f32 and the static helper load_tail_reduce_minmax_f32 are ordinary functions with proved bodies (no forwarder shortcut); store-to-undef conversions in the VC proofs use the QCP library lemmas store_uint[64]_undef_store_uint[64].',
        'qcp_assert is declared by the unit with Require c != 0 (assert(c) => qcp_assert(c)): every assert in the kernels becomes a proof obligation.',
        'Partial correctness (QCP VC soundness), no termination theorem.',
        'Intrinsics need no C body: contracts are the trusted ISA model, one shared library per ISA (intrinsic_contract_libraries), validated by differential tests (faithfulness evidence, not proof).',
        'RVV contracts qcp_p_vle32_v_f32m8 / qcp_p_vle32_v_f32m1 / qcp_p_vfredmax_vs_f32m8_f32m1 quantify the tail lanes existentially (`exists T`): RVV 1.0 tail-agnostic nondeterminism; the defined lanes are functional. vsetvl is the relation vsetvl_rel.',
        'The only non-library, non-proved primitive is qcp_bits32 (comparator): a bit-pattern read of a float, see primitives.',
        'outputs_related is same_bits (identical bit pattern, or both NaN), stricter than numeric equality (+0 and -0 are different observations).',
        'QCP 32-bit truncation of `while (a)` on size_t, name-capture defect and by-value-struct stale resource are QCP defects worked around (see REPORT.md).',
        'QCP / Coq / AUXLib / SimpleC libraries are reused as installed (allowlisted axioms in proof/assumptions-allowlist.txt).',
    ],
    'tools': {'qcp': '2.1.4', 'coq': '8.20.1', 'qcp_flags': 'qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info'},
    'witness': {
        'file': 'proof/witness/NonEmpty.v',
        'statement': 'generated by proof/lib/gates.py from the hypotheses of the QCP goal equivalent_safety_wit_1 (= the Require of spec.c::equivalent)',
        'instance': 'batch = 4, X = [1.0], Init = 1.0, VLMAX = 32 (VLEN 128), vf = min(avl, 32); input at 40, out_neon at 44, out_rvv at 48',
    },
    'primitives': {
        'qcp_bits32': {
            'contract': prim_contract,
            'note': 'comparator.c: declaration only (no C body). Returns the 32-bit IEEE bit pattern of a float (QCP offers no float->bits cast in C). Its contract is the Coq function bits_of_fp32 of SimpleC FloatLib applied to the argument (functional, no existential); every other function reachable from equivalent is proved or a library intrinsic. FLAGGED for supervisor review.',
        },
    },
    'intrinsic_contract_libraries': {
        'policy': 'user decision 11-07: one shared contract library per ISA, functional contracts, named Coq lane functions differential-tested against the real instructions (gate intrinsic_difftest; per-run summary in <run>/difftest/summary.json)',
        'neon': {
            'isa': 'AArch64 NEON (qemu-aarch64-static)',
            'files': lib(['contracts/neon/decls.h', 'contracts/neon/frontend.h', 'contracts/neon/Model.v', 'contracts/neon/NeonLanes.v'] +
                         sorted(str(q.relative_to(W)) for q in (W / 'contracts/neon/include').rglob('*') if q.is_file())),
            'intrinsics': {
                'qcpo_vmaxq_f32 / qcpo_vmax_f32': 'FMAX Vd.4S / 2S: neon_fmax per lane (out-parameter form)',
                'qcpo_vpmax_f32': 'FMAXP Vd.2S: pack32 (neon_fmax l0 l1) (neon_fmax m0 m1)',
                'qcpo_vget_lane_f32(.,0)': 'lane32 v 0',
                'qcpo_vld1q_f32 / qcpo_vld1q_dup_f32 / qcpo_vld1_f32 / qcpo_vld1_dup_f32': 'bits of Znth (idx+i) (floats flushed with fz)',
                'qcpo_vget_low_f32 / qcpo_vget_high_f32': 'pack32 of lanes 0,1 / 2,3',
                'qcp_copy_float32x4_t / qcp_copy_float32x2_t': 'vector copy (dst undefined before, equal to src after)',
                'xnn_max_f32 / xnn_loadu_f32 / xnn_set1_f32 / load_tail_reduce_minmax_f32 (original functions)': 'proved bodies in the unit; the tail result is tail_red',
            },
        },
        'rvv': {
            'isa': 'RISC-V RVV 1.0 (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>,vext_spec=v1.0), VLEN 128/256/512, rvv_ta_all_1s false and true',
            'files': lib(['contracts/rvv/decls.h.in', 'contracts/rvv/frontend.h.in', 'contracts/rvv/Model.v.in', 'contracts/rvv/RvvLanes.v']),
            'intrinsics': {
                'vsetvl_e32m8': 'vsetvl_rel (relation: RVV 1.0 three-segment model, checked per case by a Coq proof)',
                'qcp_p_vle32_v_f32m8 / qcp_p_vle32_v_f32m1': 'vle32_list vl L (tail lanes: exists T)',
                'qcp_p_vfmax_vv_f32m8_tu': 'vfmax_tu_list (rvv_fmax per lane, tail undisturbed)',
                'qcp_p_vfredmax_vs_f32m8_f32m1': 'vredmax_val (fold rvv_fmax over vl lanes onto the scalar element)',
                'qcp_p_vfmv_f_s_f32m1_f32': 'lane 0 as float',
            },
        },
        'cex_c_level': {
            'policy': 'COMMON-RULES gate 3 (audit 11-09): the main result "original not equivalent" is re-run by the gate on the unmodified impl/ kernels: A compiled for aarch64 and run on qemu-aarch64, B compiled for riscv64 (+v) and run on qemu-riscv64 at VLEN 128/256/512 x rvv_ta_all_1s false/true; witness batch=4, X=[1.0], Init=NaN gives A = 7fc00000, B = 3f800000; every NaN case (NaN in Init or X, not all NaN) gives A NaN / B non-NaN; every NaN-free case is related (controls). QEMU 7.2 results are compared byte for byte with the shipped expected_results.json.',
            'files': lib(['proof/cex/harness.c', 'proof/cex/expected_results.json', 'proof/lib/cexrun.py']),
        },
        'difftest_harness': lib(['proof/difftest/pool.h', 'proof/difftest/neon_dt.c', 'proof/difftest/rvv_dt.c', 'proof/lib/difftest.py']),
    },
}
(W / 'ledger.json').write_text(json.dumps(ledger, indent=2, ensure_ascii=False) + '\n')
print('ledger written;', prim_contract)
