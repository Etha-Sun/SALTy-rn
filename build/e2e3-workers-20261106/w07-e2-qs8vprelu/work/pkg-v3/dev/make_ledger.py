#!/usr/bin/env python3
"""dev: (re)generate ledger.json with current sha256 values.  run from work/."""
import hashlib
import json


def h(p):
    return hashlib.sha256(open(p, "rb").read()).hexdigest()


def fl(paths):
    return [{"path": p, "sha256": h(p)} for p in paths]


rvv_map = {
    "__riscv_vsetvl_e8m1": {"instruction": "vsetvli e8,m1", "coq": "vsetvl_rel N avl vl (RVV 1.0 three-section relation)", "difftest": "vsetvl (every hardware (VLEN, avl, vl) proved to satisfy vsetvl_rel)"},
    "qcp_p_vle8_v_i8m1": {"instruction": "vle8.v", "coq": "vle8_rel: defined lanes = loaded bytes; tail lanes unconstrained (tail-agnostic)", "difftest": "vle8"},
    "qcp_p_vse8_v_i8m1": {"instruction": "vse8.v", "coq": "vse8_res n m V W", "difftest": "vse8"},
    "qcp_p_vsext_vf4_i32m4": {"instruction": "vsext.vf4", "coq": "lane_vsext", "difftest": "vsext"},
    "qcp_p_vsub_vx_i32m4": {"instruction": "vsub.vx", "coq": "lane_vsub (wrap32)", "difftest": "vsub"},
    "qcp_p_vmslt_vx_i32m4_b8": {"instruction": "vmslt.vx", "coq": "lane_vmslt", "difftest": "vmslt"},
    "qcp_p_vmul_vv_i32m4": {"instruction": "vmul.vv", "coq": "lane_vmul (wrap32)", "difftest": "vmul"},
    "qcp_p_vmerge_vvm_i32m4": {"instruction": "vmerge.vvm", "coq": "lane_vmerge", "difftest": "vmerge"},
    "qcp_p_vfmv_v_f_f32m4": {"instruction": "vfmv.v.f", "coq": "lane_vfmv (bit-exact)", "difftest": "vfmv"},
    "qcp_p_vfmerge_vfm_f32m4": {"instruction": "vfmerge.vfm", "coq": "lane_vfmerge (bit-exact)", "difftest": "vfmerge"},
    "qcp_p_vfcvt_f_x_v_f32m4": {"instruction": "vfcvt.f.x.v (frm=RNE)", "coq": "lane_vfcvt (bit-exact)", "difftest": "vfcvt"},
    "qcp_p_vfmul_vv_f32m4": {"instruction": "vfmul.vv (frm=RNE)", "coq": "lane_vfmul", "difftest": "vfmul (NaN-equal)"},
    "qcp_p_vfmax_vf_f32m4": {"instruction": "vfmax.vf", "coq": "lane_vfmax (rvv_fmax)", "difftest": "vfmax (NaN-equal)"},
    "qcp_p_vfmin_vf_f32m4": {"instruction": "vfmin.vf", "coq": "lane_vfmin (rvv_fmin)", "difftest": "vfmin (NaN-equal)"},
    "qcp_p_vfadd_vf_f32m4": {"instruction": "vfadd.vf (frm=RNE)", "coq": "lane_vfadd", "difftest": "vfadd (NaN-equal)"},
    "qcp_p_vreinterpret_v_f32m4_i32m4": {"instruction": "none (register reinterpret)", "coq": "identity on lane bits", "difftest": "exercised by every float test (results are read back through this reinterpret)"},
    "qcp_p_vnclip_wx_i16m2": {"instruction": "vnclip.wx shift 0 (vxrm RNU)", "coq": "lane_vnclip16 (sat16)", "difftest": "vnclip16"},
    "qcp_p_vnclip_wx_i8m1": {"instruction": "vnclip.wx shift 0 (vxrm RNU)", "coq": "lane_vnclip8 (sat8)", "difftest": "vnclip8"},
    "qcp_p_copy_vfloat32m4_t": {"instruction": "none (C struct assignment emitted by the tool, rule for by-value vector copies)", "coq": "R = A", "difftest": "n/a", "body_executed_by": "wrapper_exec"},
    "qcp_p_copy_vint32m4_t": {"instruction": "none (C struct assignment emitted by the tool)", "coq": "R = A", "difftest": "n/a", "body_executed_by": "wrapper_exec"},
}
x86_map = {}
for callee, ins, coq, dt in [
    ("qcpo__mm256_sub_epi32", "vpsubd", "x86_sub_epi32_list", "sub_epi32"),
    ("qcpo__mm256_mullo_epi32", "vpmulld", "x86_mullo_epi32_list", "mullo_epi32"),
    ("qcpo__mm256_cmpgt_epi32", "vpcmpgtd", "x86_cmpgt_epi32_list", "cmpgt_epi32"),
    ("qcpo__mm256_mul_ps", "vmulps (MXCSR RNE, DAZ/FTZ off)", "x86_mul_ps_list", "mul_ps (NaN-equal)"),
    ("qcpo__mm256_add_ps", "vaddps (MXCSR RNE, DAZ/FTZ off)", "x86_add_ps_list", "add_ps (NaN-equal)"),
    ("qcpo__mm256_min_ps", "vminps (returns 2nd operand on NaN / equal)", "x86_min_ps_list", "min_ps"),
    ("qcpo__mm256_max_ps", "vmaxps (returns 2nd operand on NaN / equal)", "x86_max_ps_list", "max_ps"),
    ("qcpo__mm256_blendv_epi8", "vpblendvb", "x86_blendv_epi8_list", "blendv_epi8"),
    ("qcpo__mm256_blendv_ps", "vblendvps", "x86_blendv_ps_list", "blendv_ps"),
    ("qcpo__mm256_cvtepi32_ps", "vcvtdq2ps (MXCSR RNE)", "x86_cvtepi32_ps_list", "cvtepi32_ps"),
    ("qcpo__mm256_castsi256_ps", "none (register reinterpret)", "x86_cast256_list", "cast256"),
    ("qcpo__mm256_castps_si256", "none (register reinterpret)", "x86_cast256_list", "cast256"),
    ("qcpo__mm256_setzero_si256", "vpxor", "x86_setzero_list", "setzero"),
    ("qcpo__mm256_set1_epi32", "vpbroadcastd", "x86_set1_epi32_list", "set1_epi32"),
    ("qcpo__mm256_set1_ps", "vbroadcastss", "x86_set1_ps_list", "set1_ps"),
    ("qcpo__mm256_castsi256_si128", "none (register narrowing)", "x86_castsi256_si128_list", "castsi256_si128"),
    ("qcpo__mm256_extracti128_si256", "vextracti128", "x86_extracti128_list", "extracti128"),
    ("qcpo__mm256_cvtepi8_epi32", "vpmovsxbd", "x86_cvtepi8_epi32_list", "cvtepi8_epi32"),
    ("qcpo__mm_packs_epi32", "vpackssdw", "x86_packs_epi32_list", "packs_epi32"),
    ("qcpo__mm_packs_epi16", "vpacksswb", "x86_packs_epi16_list", "packs_epi16"),
    ("qcpo__mm_srli_epi64", "vpsrlq", "x86_srli_epi64_list", "srli_epi64"),
    ("qcpo__mm_srli_epi32", "vpsrld", "x86_srli_epi32_list", "srli_epi32"),
    ("qcpo__mm_loadu_si64", "vmovq load", "x86_loadu_si64_list", "loadu_si64"),
    ("qcpo__mm_loadu_si128", "vmovdqu load", "x86_loadu_si128_list", "loadu_si128"),
    ("qcpo__mm_storeu_si64", "vmovq store", "x86_storeu_si64_list", "storeu_si64"),
    ("qcpo__mm_storeu_si32", "vmovd store", "x86_storeu_si32_list", "storeu_si32"),
    ("qcpo__mm_storeu_si16", "vpextrw/mov store", "x86_storeu_si16_list", "storeu_si16"),
    ("qcpo__mm_extract_epi8", "vpextrb", "x86_extract_epi8_val", "extract_epi8"),
    ("qcp_copy___m128i", "none (C struct assignment emitted by the tool)", "R = A", "n/a"),
]:
    x86_map[callee] = {"instruction": ins, "coq": coq, "difftest": dt}
    if dt == "n/a":
        x86_map[callee]["body_executed_by"] = "wrapper_exec"
rvv_fns = ["vsetvl", "vsext", "vsub", "vmul", "vmslt", "vmerge", "vfmv", "vfmerge", "vfcvt", "vfmul", "vfmax", "vfmin", "vfadd", "vnclip16", "vnclip8", "vle8", "vse8"]
x86_fns = ["sub_epi32", "mullo_epi32", "cmpgt_epi32", "mul_ps", "add_ps", "min_ps", "max_ps", "blendv_epi8", "blendv_ps", "cvtepi32_ps",
           "cast256", "castsi256_si128", "extracti128", "cvtepi8_epi32", "set1_epi32", "set1_ps", "setzero", "packs_epi32", "packs_epi16",
           "srli_epi64", "srli_epi32", "extract_epi8", "loadu_si64", "loadu_si128", "storeu_si64", "storeu_si32", "storeu_si16"]

led = {
    "package": "qs8-vprelu-avx2-u16-vs-rvv-u1v",
    "schema": "vekto-package-v3",
    "status": "complete (pkg-v3): gate = proof/check.py --run-dir <empty dir> [--jobs 32]; a complete run writes <run-dir>/status.json with passed=true (see REPORT.md for the run that did)",
    "kernel": "XNNPACK qs8-vprelu: A = qs8-vprelu-avx2-u16.c (x86 AVX2), B = qs8-vprelu-rvv-u1v.c (frozen RVV target, written by the worker; benchmark/XNNPACK @ 867d5a34 has no RVV kernel for it)",
    "sources": {
        "impl/qs8-vprelu-avx2-u16.c": {"path": "impl/qs8-vprelu-avx2-u16.c", "sha256": h("impl/qs8-vprelu-avx2-u16.c"),
                                       "origin": "benchmark/XNNPACK/src/qs8-vprelu/gen/qs8-vprelu-avx2-u16.c (byte-identical)"},
        "target/qs8-vprelu-rvv-u1v.c": {"path": "target/qs8-vprelu-rvv-u1v.c", "sha256": h("target/qs8-vprelu-rvv-u1v.c"),
                                        "origin": "worker-written RVV target (see REPORT.md target_generation); frozen; QEMU-differential-tested against AVX2"},
    },
    "tool": {"name": "rvv_ptr_lower", "version": "1.14.0", "sha256": h("tool/rvv_ptr_lower/rvv_ptr_lower.py"),
             "approved_sha256": "6c77a19e228a2aa81c48b4f7a8b389049a0a22391b25d9390ef63ff90e5fedd3",
             "snapshot": "tool/rvv_ptr_lower/ is a verbatim copy of the repository-approved /srv/home/yuechunsun/tools/lean/tools/rvv_ptr_lower v1.14.0 (supervisor 11-09: sha256 6c77a19e...dd3); check.py stage identity requires the in-package tool's sha256 to equal approved_sha256; a later change of the shared tool cannot alter this package",
             "snapshot_files": fl(["tool/rvv_ptr_lower/rvv_ptr_lower.py", "tool/rvv_ptr_lower/config.json", "tool/rvv_ptr_lower/config-neon-xc.json"]),
             "use": "RVV: --isa rvv (21 rewrites, 0 rejections); the annotated unit proof/units/rvv/kernel.c.in is token-identical to the tool output (comments only added; checked by check.py stage lowering)",
             "x86": "--isa x86 (normalisation + qcp_x86_ptr_ops pointer-form wrappers, 190 rewrites); proof/gen/gen_avx_unit.py builds the QCP unit from proof/lowered/x86/*.normalized.c and adds only the contract/Inv/cut annotations (no source edit; stage contract_eq re-checks that the proved program equals the tool output up to comments)",
             "v1_13_to_v1_14": "re-running v1.14.0 on the same inputs gives byte-identical .c/.h outputs; only the version string in the generated headers and *.json differs, so no proof was redone (supervisor condition 11-09)"},
    "lowering": [{"name": "rvv", "input": "target/qs8-vprelu-rvv-u1v.c", "isa": "rvv", "lowered_dir": "proof/lowered/rvv"},
                 {"name": "x86", "input": "impl/qs8-vprelu-avx2-u16.c", "isa": "x86", "lowered_dir": "proof/lowered/x86"}],
    "environment_premises": {
        "RVV": "frm = RNE; vxrm = RNU used only for vnclip with shift 0 (rounding irrelevant at shift 0); RVV 1.0 vsetvl non-deterministic three-section model; tail-agnostic (tail lanes arbitrary); VLEN checked: 128, 256, 512 (LMUL e8m1 / i16m2 / i32m4 / f32m4 all hold VLEN/8 lanes)",
        "x86": "MXCSR = RNE (round-to-nearest-even), DAZ = 0, FTZ = 0; AVX2 + F16C not used; little-endian",
        "NEON": "not used",
        "C layout": "params union of spec.c: scalar fields int32/float, 4 bytes each, at offsets 4*k in declaration order (used only by the non-emptiness witness, proof/witness/)",
        "HVX": "not done this round (QEMU 7.2 / 11.1.3 cannot execute the fp32 IEEE-sf / qf32 instructions the algorithm needs; no unverified-premise model was written)",
    },
    "conditions": [{
        "id": "C-010", "marker": "[VEKTO-C-候选]", "status": "supervisor ruling 11-07 (narrowed to what the proofs use); awaiting review",
        "text": "-2147483648 <= mn - zpo <= 2147483647, -2147483648 <= mx - zpo <= 2147483647, -2147483648 <= 1262485504 - zpo <= 2147483647 (no int8 range on zpa/zpb/zpo)",
        "source": "xnn_init_qs8_vprelu_scalar_params (microparams-init.c:937-960): zero points come from int8 quantisation parameters, which satisfy these conjuncts",
        "why": "C undefined behaviour (signed int32 overflow) in the shared scalar prelude: output_min - output_zero_point, output_max - output_zero_point, 0x4B400000 - output_zero_point",
        "used_by_proof": "exactly these three int32-range conjuncts (they are in the Require of spec.c and of both callee contracts); no int8 range on any zero point is assumed (both kernels subtract with wrapping vector arithmetic)",
        "original_non_equivalence": "none: differential tests with arbitrary int32 zero points (earlier mode 2) show AVX2 and RVV agree",
    }],
    "bridge": {"files": fl(["spec.c", "proof/bridge/bridge.c", "proof/bridge/compare.c", "proof/c/PreluBridge/avx_char.strategies", "proof/c/PreluBridge/avx_strat_defs.h",
                            "proof/coq/PreluBridge/avx_char_strategy_proof.v", "proof/coq/PreluBridge/header.v", "proof/coq/PreluBridge/hand.v",
                            "proof/gen/bridge_unit.py", "proof/gen/gen_bridge_body.py"]),
               "note": "check.py stage `bridge`: QCP on spec.c::equivalent with the AVX2/RVV contracts and the comparator body; 15 VCs, each proved (hand.v or uniform tactic); no Admitted"},
    "avx2": {"files": fl(["proof/bridge/PreluX86.v", "proof/bridge/AvxVC.v", "proof/bridge/AvxMath.v", "proof/bridge/AvxChar.v",
                          "proof/gen/gen_avx_unit.py", "proof/gen/gen_body_avx.py", "proof/coq/PreluAvx/Model.v", "proof/coq/PreluAvx/hand.v.in",
                          "proof/coq/PreluAvx/parts_header.v.in", "proof/coq/PreluAvx/checked_header.v.in", "proof/coq/PreluAvx/header.v.in"]),
             "note": "check.py stage `avx2_vc`: QCP (--no-float-finite-vc, 96 GiB, 7200 s) on the unit built from the tool output; 380 VCs; each proved in one of 32 Part files (hand.v.in: 19 hand proofs; the rest one uniform tactic per VC class); Checked.v ascribes flat_goal.VC_Correct; Print Assumptions of every VC vs the allowlist; the loop invariants/cuts (TAIL_FACTS / CUT_FACTS) are annotations in the unit, not edits of the source",
             "qcp_flags": "qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info -slp proof/c/PreluAvx PreluAvx"},
    "observation": "spec/observation.v: outputs_related x y := x = y over the two int8 output buffers (byte-exact)",
    "nan_policy": "Final observation is the int8 output; NaN payloads are not observable: the clamp (fmin/fmax) removes NaN before the magic-bias add (proved in PreluCore.v prelu_core_x86_rvv, covering NaN/Inf/+-0/denormal multipliers). Lane-function difftests compare arithmetic results (vfmul, vfadd, vfmax, vfmin; x86 mul_ps, add_ps) NaN-equal; vfmv/vfmerge/vfcvt are bit-exact.",
    "intrinsic_contract_libraries": {
        "policy": "user decision 11-07: intrinsics need no C body; one shared library per ISA; functional contracts (named Coq lane function of input lanes; resources correspond); each named function differential-tested against the real instruction (faithfulness evidence, not proof). RVV tail lanes are unconstrained (tail-agnostic); vsetvl is the relation vsetvl_rel.",
        "rvv": {
            "isa": "RISC-V RVV 1.0 (qemu-riscv64 7.2 and 11.1.3, -cpu rv64,v=true,vlen=V,vext_spec=v1.0), VLEN 128/256/512",
            "files": fl(["contracts/rvv/RvvLanes.v", "contracts/rvv/rvv_contracts.h.in", "contracts/common/FpCompute.v", "proof/bridge/PreluCore.v",
                         "difftest/rvv/hw.c", "difftest/rvv/run.py", "difftest/coqc_wrap.py"]),
            "intrinsics": rvv_map,
        },
        "x86": {
            "isa": "x86-64 AVX2 (gcc -mavx2, native)",
            "files": fl(["contracts/x86/X86Lanes.v", "contracts/x86/X86Lists.v", "contracts/x86/x86_types.h", "contracts/x86/x86_extern.h",
                         "contracts/x86/x86_decls.h", "contracts/x86/gen_x86.py", "difftest/x86/hw_list.c", "difftest/x86/run.py"]),
            "intrinsics": x86_map,
        },
    },
    "main_result": {"claim": "AVX2 u16 and RVV u1v kernels of qs8-vprelu are equivalent under spec.c::equivalent (int8 outputs byte-identical)",
                    "original_inequivalence": "not applicable: no inequivalence"},
    "wrapper_exec": {"cases": 20000, "files": fl(["difftest/wrapper_exec/run.py", "difftest/wrapper_exec/wx_harness.c",
                                                  "proof/lowered/x86/qcp_x86_ptr_ops.h", "proof/lowered/rvv/qcp_rvv_ptr_ops.h"]),
                     "note": "gate rule 6: helpers with C bodies used through contracts (the tool's pointer-form wrappers and qcp_p_copy_* / qcp_copy_*) are EXECUTED: the tool-lowered kernels compiled with the tool's wrapper header run against the original kernels (x86 native with -DQCP_XC_ALIASCHECK; RVV qemu 7.2 and 11.1.3, VLEN 128/256/512), outputs byte-identical; and check.py stage closure checks mechanically that every wrapper the kernels call is a plain forwarder over its parameters in order"},
    "difftest": {"rvv_cases": 24, "x86_cases": 500, "rvv_functions": rvv_fns, "x86_functions": x86_fns, "seed": 20261107},
    "witness": {"files": fl(["proof/witness/hdr.v", "proof/witness/NonEmpty.v", "proof/gen/witness_stmt.py"]),
                "note": "check.py stage `witness`: the statement is generated from QCP's own initial verification condition of spec.c::equivalent (every PreH hypothesis = one conjunct, the CharArray atoms and the params-field stores = the spatial part); NonEmpty.v proves it with batch = 1, all zero points/min/max = 0, all multipliers = +0.0f, all bytes 0; Print Assumptions only allowlist",
                "layout_premise": "QCP leaves eval_addr_expr and sizeof_union_type abstract, so the statement is relative to the C layout of the params union: field k of the scalar struct is at params_pre + 4*k (all fields 4 bytes, in declaration order), params_pre is 4-aligned and 64 <= params_pre <= 2^32; the nine arrays/fields are placed contiguously below/at params_pre. This is an environment premise of the non-emptiness proof only (it does not occur in any proof of equivalence)."},
    "limits": [
        "Partial correctness (QCP VC soundness), no termination theorem.",
        "Bridge proved in QCP: equivalent (AVX2 call, RVV call, comparator), CharArray split/join batch+16 <-> batch+(16) by strategy rules 13-15 with a bridge-only strategy set (proof/c/PreluBridge, rule 21 removed, QCP crashes on compare_outputs with it); the AVX2 and RVV callee contracts are discharged by the avx2_vc and rvv_vc stages.",
        "HVX: not done.",
    ],
    "tools": {"qcp": "2.1.4", "coq": "8.20.1", "qcp_flags": "qcp --arch=64 --endian=little --no-float-finite-vc --no-exec-info"},
}
json.dump(led, open("ledger.json", "w"), indent=1, ensure_ascii=False)
print("ok")
