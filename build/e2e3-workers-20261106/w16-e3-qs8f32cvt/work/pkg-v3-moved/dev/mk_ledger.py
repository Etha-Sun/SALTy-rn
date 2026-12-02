"""Writes ledger.json (sha256 values computed from the package files). Development helper; proof/check.py verifies the result."""
import hashlib
import json
import sys
from pathlib import Path

W = Path('/srv/home/yuechunsun/tools/lean/build/e2e3-workers-20261106/w16-e3-qs8f32cvt/work/pkg-v3')
sys.path.insert(0, str(W / 'proof/lib'))
import gates  # noqa: E402


def sha(p):
    return hashlib.sha256((W / p).read_bytes()).hexdigest()


def files(*paths):
    return [{'path': p, 'sha256': sha(p)} for p in paths]


NEON_IN = 'impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c'
X86_IN = 'impl/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c'
T110 = 'tools/rvv_ptr_lower'
TV = 'tools-vendor/root/'

intr_neon = sorted(gates.library_declarations((W / 'contracts/neon/frontend.h').read_text()))
intr_x86 = sorted(gates.library_declarations((W / 'contracts/x86/frontend.h').read_text()))

neon_map = {
    'vdupq_n_s16': ['DUP Vd.8H', 'eight copies of v (contract formula)', 'neon_dt.c VDUP16'],
    'vdupq_n_f32': ['DUP Vd.4S', 'four copies of v (contract formula)', 'neon_dt.c VDUPF'],
    'vld1_s8': ['LD1 {Vt.8B}', 'Znth (i+j) T (contract formula)', 'neon_dt.c VLD1'],
    'qcp_vget_low_s16': ['low half of int16x8', 'lanes a0..a3 (contract formula)', 'neon_dt.c GETLO16'],
    'qcp_vget_high_s16': ['high half of int16x8', 'lanes a4..a7 (contract formula)', 'neon_dt.c GETHI16'],
    'qcp_vmovl_s16': ['SXTL Vd.4S', 'int32 lane j = int16 lane j (contract formula; sign extension is the identity on signed values)', 'neon_dt.c MOVL'],
    'qcp_vaddw_s8': ['SADDW Vd.8H', 'n_addw16 (16-bit wrap-around add of the sign-extended byte)', 'neon_dt.c ADDW'],
    'qcp_vcvtq_f32_s32': ['SCVTF Vd.4S', 'n_cvt_s32_f32 (= fp32_of_Z_c, round to nearest even)', 'neon_dt.c CVTF'],
    'qcp_vget_low_f32': ['low half of float32x4', 'lanes a0..a1 (contract formula)', 'neon_dt.c GETLOF'],
    'qcp_vget_high_f32': ['high half of float32x4', 'lanes a2..a3 (contract formula)', 'neon_dt.c GETHIF'],
    'qcp_vmulq_f32': ['FMUL Vd.4S', 'n_mul_ok (relation: exactly the IEEE product when the product is not a NaN; any NaN when it is a NaN)', 'neon_dt.c MULF'],
    'qcp_vst1q_f32': ['ST1 {Vt.4S}', 'n_l4 (four float cells; neighbours untouched)', 'neon_dt.c ST4'],
    'qcp_vst1_f32': ['ST1 {Vt.2S}', 'n_l2 (two float cells; neighbours untouched)', 'neon_dt.c ST2'],
    'qcp_vst1_lane_f32': ['ST1 {Vt.S}[lane]', 'n_l1 (n_sel2 lane); one float cell', 'neon_dt.c ST1L'],
    'qcp_assert': ['assert(c) of the kernel source (assert -> qcp_assert rewrite by the rule tool)', 'proof obligation: the condition must hold (not an assumption)', 'not an instruction'],
}
x86_map = {
    'qcpo__mm256_set1_epi32': ['_mm256_set1_epi32', 'avx_set1_epi32_list', 'x86_dt.c SET1E'],
    'qcpo__mm256_set1_ps': ['_mm256_set1_ps', 'avx_set1_list', 'x86_dt.c SET1P'],
    'qcpo__mm_loadl_epi64': ['_mm_loadl_epi64', 'avx_loadl_epi64_list', 'x86_dt.c LOADL'],
    'qcpo__mm256_cvtepi8_epi32': ['_mm256_cvtepi8_epi32', 'avx_cvtepi8_epi32_list', 'x86_dt.c CVT8'],
    'qcpo__mm256_cvtepi32_ps': ['_mm256_cvtepi32_ps', 'avx_cvtepi32_ps_list (= fp32_of_Z_c per lane)', 'x86_dt.c CVTPS'],
    'qcpo__mm256_sub_epi32': ['_mm256_sub_epi32', 'avx_sub_epi32_list', 'x86_dt.c SUB'],
    'qcpo__mm256_mul_ps': ['_mm256_mul_ps', 'avx_mul_ok (relation per lane, x_mul_ok: exactly the IEEE product when the product is not a NaN; any NaN when it is a NaN)', 'x86_dt.c MUL'],
    'qcpo__mm256_castps256_ps128': ['_mm256_castps256_ps128', 'avx_cast256_128_list', 'x86_dt.c CAST'],
    'qcpo__mm256_extractf128_ps': ['_mm256_extractf128_ps(.,1)', 'avx_extractf128_hi_list', 'x86_dt.c EXTR'],
    'qcpo__mm256_storeu_ps': ['_mm256_storeu_ps', 'avx_storeu256_list', 'x86_dt.c ST256'],
    'qcpo__mm_movehl_ps': ['_mm_movehl_ps', 'avx_movehl_list', 'x86_dt.c MOVEHL'],
    'qcpo__mm_storeu_ps': ['_mm_storeu_ps', 'avx_storeu128_list', 'x86_dt.c ST128'],
    'qcpo__mm_storel_pi': ['_mm_storel_pi', 'avx_storel_pi_list', 'x86_dt.c STL'],
    'qcpo__mm_store_ss': ['_mm_store_ss', 'avx_store_ss_list', 'x86_dt.c STSS'],
    'qcp_assert': ['assert(c) of the kernel source', 'proof obligation: the condition must hold (not an assumption)', 'not an instruction'],
    'qcp_copy___m256': ['tool-synthesised struct assignment of __m256 (rule tool, qcp_x86_ptr_ops.h)', 'dst lanes = src lanes (contract formula)', 'not an instruction; PENDING SUPERVISOR REVIEW as a library class'],
    'qcp_copy___m256i': ['tool-synthesised struct assignment of __m256i', 'dst lanes = src lanes (contract formula)', 'not an instruction; PENDING SUPERVISOR REVIEW as a library class'],
    'qcp_copy___m128': ['tool-synthesised struct assignment of __m128', 'dst lanes = src lanes (contract formula)', 'not an instruction; PENDING SUPERVISOR REVIEW as a library class'],
}
for names, m in ((intr_neon, neon_map), (intr_x86, x86_map)):
    assert sorted(m) == sorted(names), (sorted(set(m) ^ set(names)))

ledger = {
    'package': 'qs8-f32-vcvt-neon-u32-vs-avx2-u16',
    'schema': 'vekto-package-v2',
    'kernel': 'XNNPACK qs8-f32-vcvt: A = qs8-f32-vcvt-neon-u32.c (AArch64 NEON), B = qs8-f32-vcvt-avx2-u16.c (x86 AVX2); benchmark/XNNPACK @ 867d5a34; computation (x - zero_point) * scale',
    'xnnpack_commit': '867d5a34',
    'sources': {
        NEON_IN: {'path': NEON_IN, 'sha256': sha(NEON_IN), 'origin': 'benchmark/XNNPACK/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c (A), byte-identical', 'xnnpack': 'src/qs8-f32-vcvt/gen/qs8-f32-vcvt-neon-u32.c'},
        X86_IN: {'path': X86_IN, 'sha256': sha(X86_IN), 'origin': 'benchmark/XNNPACK/src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c (B), byte-identical', 'xnnpack': 'src/qs8-f32-vcvt/gen/qs8-f32-vcvt-avx2-u16.c'},
    },
    'trees': {
        'rule-tool-v1.14.0': {'path': TV + T110, 'tree_sha256': gates.tree_sha(W / (TV + T110)),
                              'origin': 'repository tools/rvv_ptr_lower (v1.14.0, rvv_ptr_lower.py sha256 6c77a19e...) vendored verbatim; used for both kernels'},
    },
    'tools': {
        T110: {'version': 'rvv_ptr_lower 1.14.0 (repository)', 'rvv_ptr_lower_sha256': sha(TV + T110 + '/rvv_ptr_lower.py'), 'config_sha256': sha(TV + T110 + '/config.json')},
    },
    'lowering': [
        {'name': 'x86', 'input': X86_IN, 'isa': 'x86', 'tool_dir': T110, 'lowered_dir': 'proof/lowered/x86'},
        {'name': 'neon', 'input': NEON_IN, 'isa': 'neon', 'tool_dir': T110, 'lowered_dir': 'proof/lowered/neon'},
    ],
    'environment_premises': {
        'NEON': 'AArch64 (little-endian); FPCR.RMode = RN (round to nearest even), FPCR.FZ = 0, FPCR.DN = 0 (default NaN off); no FPSR flag observed',
        'x86': 'x86-64 AVX2; MXCSR rounding mode RNE, DAZ = 0, FTZ = 0; no exception flag observed',
        'RVV': 'not used',
        'HVX': 'not used',
    },
    'conditions': [
        {'id': 'C-007', 'where': 'spec.c Require: -128 <= zero_point <= 127', 'basis': 'XNNPACK init functions take int8_t zero points (L1 step 1); the original kernels differ outside [-32640, 32640] and, on hardware, NaN payloads only differ inside the int8 range',
         'status': 'registered in CONDITIONS; pairing result is re-proved here for NEON vs AVX2'},
        {'id': 'W16-local-1', 'where': 'spec.c Require: Zlength(X) == batch + 7 (input holds batch + 7 readable bytes)', 'basis': 'both kernels are XNN_OOB_READS (last vector load reads up to 7 bytes past input[batch)); XNNPACK callers provide XNN_EXTRA_BYTES (same type as C-015)',
         'status': 'candidate, needs supervisor review'},
        {'id': 'W16-local-2', 'where': 'spec.c Require: batch <= 2^61 - 1', 'basis': 'object-size bound: the 4*batch bytes of one output buffer are representable (ptrdiff_t)', 'status': 'candidate, needs supervisor review'},
        {'id': 'W16-local-3', 'where': 'spec.c Require: 0 < batch', 'basis': 'both kernels begin with assert(batch != 0)', 'status': 'candidate, needs supervisor review'},
    ],
    'counterexample_original_not_equivalent': {
        'summary': 'A != B on the original input domain: NEON computes vdupq_n_s16(-zero_point) and vaddw_s8 in 16 bits (wraps for |zero_point| > 32640 and for zero_point = -32768), AVX2 subtracts in 32 bits',
        'agree_range': 'zero_point in [-32640, 32640] (value-wise; NaN payload bits differ on hardware)',
        'evidence': 'gate original_inequivalence_c_level (proof/lib/cexrun.py, proof/cex/); REPORT.md',
    },
    'observation': 'spec/observation.v: outputs_related L R := Forall2 same_value L R; same_value a b := fp32_eq a b \\/ (isNaN a /\\ isNaN b) (numerically equal or both NaN; NaN sign/payload not observed)',
    'intrinsic_contract_libraries': {
        'policy': 'user decision 11-07: intrinsics need no C body and no body proof; one shared contract library per ISA; functional contracts (return value / written lane = named Coq function of the input lanes, resources before/after correspond); every named Coq function is differential-tested against the real instruction (check.py gate intrinsic_difftest, summary in run/difftest/summary.json)',
        'neon': {
            'isa': 'AArch64 NEON (qemu-aarch64-static)',
            'files': files('contracts/neon/frontend.h', 'contracts/neon/vcvt_array_def.h', 'contracts/neon/vcvt_neon_arrays.strategies',
                           'contracts/neon/vcvt_neon_arrays_strategy_proof.v', 'proof/bridge/lanes/NeonLanes.v', 'proof/bridge/lanes/NeonModel.v'),
            'intrinsics': intr_neon,
            'map': {k: {'instruction': v[0], 'coq': v[1], 'difftest': v[2]} for k, v in neon_map.items()},
        },
        'x86': {
            'isa': 'x86-64 AVX2 (native, gcc -mavx2)',
            'files': files('contracts/x86/frontend.h', 'contracts/x86/vcvt_array_def.h', 'contracts/x86/vcvt_x86_arrays.strategies',
                           'contracts/x86/vcvt_x86_arrays_strategy_proof.v', 'proof/bridge/lanes/AvxLanes.v', 'proof/bridge/lanes/X86Model.v'),
            'intrinsics': intr_x86,
            'map': {k: {'instruction': v[0], 'coq': v[1], 'difftest': v[2]} for k, v in x86_map.items()},
        },
        'shared_files': files('proof/bridge/lanes/LaneBase.v', 'proof/bridge/lanes/FpCompute.v', 'proof/bridge/lanes/LaneLists.v'),
        'difftest_harness': files('proof/difftest/neon_dt.c', 'proof/difftest/x86_dt.c', 'proof/lib/difftest.py'),
        'forwarding_wrappers': 'none: neither kernel calls an xnn_* wrapper or static inline helper; the intrinsics are called directly',
        'qcp_copy_note': 'qcp_copy___m* are struct assignments synthesised by the rule tool (qcp_x86_ptr_ops.h macros *(d) = *(s)); here they are contract-library entries (dst lanes = src lanes). Supervisor to decide whether this class is acceptable.',
    },
    'cex_c_level': {
        'policy': 'COMMON-RULES gate 3 (audit 11-09): the main result "original A != B" is re-run by the gate on the unmodified impl/ kernels (byte-identical to benchmark/XNNPACK @ 867d5a34, checked by the identity gate): A compiled for aarch64 (zig cc) and run on qemu-aarch64, B compiled natively (gcc -mavx2); witnesses (zero_point, x=-128/0, scale 1.0, batch 1) -2147483647: A=c3010000 B=4effffff; 32641: A=46fffe00 B=c7000100; -32768 with x=0: A=c7000000 B=47000000; every zero_point outside [-32640, 32640] has an unrelated lane (whole int8 range as input); every zero_point inside has all lanes related (incl. Inf/NaN/subnormal scales, tails); results compared byte for byte with the shipped expected_results.json',
        'files': files('proof/cex/harness.c', 'proof/cex/expected_results.json', 'proof/lib/cexrun.py'),
    },
    'assumptions_allowlist': {'path': 'proof/assumptions-allowlist.txt', 'sha256': sha('proof/assumptions-allowlist.txt'),
                              'origin': 'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'},
    'proof_chunks': {'neon': 32, 'x86': 32},
    'witness': {'file': 'proof/witness/NonEmpty.v', 'sha256': sha('proof/witness/NonEmpty.v'),
                'statement': 'generated by proof/lib/gates.py from the QCP goal equivalent_partial_solve_wit_1_aux (= the Require of spec.c::equivalent)',
                'instance': 'batch = 1; input = 8 zero bytes; out_neon, out_avx = uninitialised float cells'},
    'limits': [
        'Partial correctness (QCP VC soundness), no termination theorem.',
        'The proof is for the original sources under condition C-007 (int8 zero point) plus the candidate conditions of the spec.c Require; the unconditional original A != B is documented in REPORT.md.',
        'Intrinsic contracts are the trusted ISA model (one shared library per ISA); faithfulness evidence is the differential test (not proof). The vmulq_f32 / _mm256_mul_ps contracts are relations (exact IEEE product unless the product is a NaN, then any NaN); NaN sign/payload are not modelled (observation does not see them).',
        'qcp_copy___m* struct-copy primitives are library entries pending supervisor review.',
    ],
}
(W / 'ledger.json').write_text(json.dumps(ledger, indent=1) + '\n')
print('ledger written')
