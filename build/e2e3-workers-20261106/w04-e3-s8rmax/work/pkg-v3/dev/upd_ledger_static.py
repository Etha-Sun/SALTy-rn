"""dev: add limits + intrinsic_contract_libraries to dev/ledger_static.json and hook mkledger.py (idempotent)."""
import json

p = 'dev/ledger_static.json'
d = json.load(open(p))
d['limits'] = [
    "Original B (impl/s8-rmax-rvv-u8v.c) is NOT equivalent to A (XN-003, counterexample in cex/): the RVV kernel proof is for V-006 (tail-undisturbed vmax), the NEON proof is for the original A; A == B_fixed is proved at VLEN 128/256/512.",
    "Partial correctness (QCP VC soundness), no termination theorem.",
    "Intrinsics need no trusted C bodies: their contracts are the trusted ISA model, one shared library per ISA (intrinsic_contract_libraries), validated by differential tests against the real instructions (faithfulness evidence, not proof). Shim bodies that exist are proved but not required by the gate.",
    "RVV contracts qcp_p_vle8_v_i8m8 / qcp_p_vle8_v_i8m1 / qcp_p_vredmax quantify the tail lanes existentially (`exists T`): this is RVV 1.0 tail-agnostic nondeterminism, the defined lanes are functional. vsetvl is the relation vsetvl_rel (RVV 1.0 three-section model). Both are flagged for supervisor review.",
    "qcp_p_vmax_vv_i8m8_tu requires vd == vs2 (qcp_a0 == qcp_a1); the kernel calls it only in that form (accepted decision).",
    "QCP / Coq / AUXLib / SimpleC libraries are reused as installed (allowlisted axioms in proof/assumptions-allowlist.txt).",
]
d['intrinsic_contract_libraries'] = {
    'policy': 'user decision 11-07: intrinsics need no C body and no body proof; one shared contract library per ISA; functional contracts (return value / written lane = named Coq function of the input lanes, resources before/after correspond; no False; no loose existentials except RVV tail-agnostic lanes); every named Coq function is differential-tested against the real instruction (proof/check.py gate intrinsic_difftest, summary in run/difftest/summary.json)',
    'neon': {
        'isa': 'AArch64 NEON (qemu-aarch64-static)',
        'files': ['shim/neon/decls.h', 'shim/neon/model.h', 'proof/coq/RmaxNeon/Model.v', 'proof/bridge/RmaxSpec.v'],
        'intrinsics': {
            'vmaxq_s8': {'instruction': 'SMAX Vd.16B', 'coq': 'lane-wise zmax', 'difftest': 'neon_dt.c VMAX'},
            'vdupq_n_s8': {'instruction': 'DUP Vd.16B', 'coq': 'v in every lane', 'difftest': 'neon_dt.c DUP'},
            'vld1q_s8': {'instruction': 'LD1 {Vt.16B}', 'coq': 'Znth (idx+i)', 'difftest': 'neon_dt.c LD'},
            'vget_low_s8 (qcp_vget_low_s8)': {'instruction': 'low half', 'coq': 'pack8 a0..a7', 'difftest': 'neon_dt.c GLOW'},
            'vget_high_s8 (qcp_vget_high_s8)': {'instruction': 'high half', 'coq': 'pack8 a8..a15', 'difftest': 'neon_dt.c GHIGH'},
            'vpmax_s8': {'instruction': 'SMAXP Vd.8B', 'coq': 'pack8 of zmax (lane8 a 2k) (lane8 a 2k+1), then the same for b', 'difftest': 'neon_dt.c VPM'},
            'vget_lane_s8(.,0)': {'instruction': 'SMOV lane 0', 'coq': 'lane8 v 0', 'difftest': 'neon_dt.c GL'},
        },
    },
    'rvv': {
        'isa': 'RISC-V RVV 1.0 (qemu-riscv64-static -cpu rv64,v=true,vlen=<VLEN>,vext_spec=v1.0), VLEN 128/256/512',
        'files': ['shim/rvv/templates/fn_vsetvl.in', 'shim/rvv/templates/fn_vle8m8.in', 'shim/rvv/templates/fn_vle8m1.in',
                  'shim/rvv/templates/fn_vmax.in', 'shim/rvv/templates/fn_vredmax.in', 'shim/rvv/templates/fn_vmvxs.in',
                  'shim/rvv/templates/frontend.h.in', 'proof/coq/RmaxRvv/Lanes.v'],
        'intrinsics': {
            '__riscv_vsetvl_e8m8': {'instruction': 'vsetvli e8,m8', 'coq': 'vsetvl_rel N avl vl (relation, RVV 1.0 three sections)', 'difftest': 'rvv_dt.c VSETVL (vsetvl_rel proved per hardware case)'},
            '__riscv_vmax_vv_i8m8_tu': {'instruction': 'vmax.vv, tail undisturbed', 'coq': 'vmax_tu_list vl M Y', 'difftest': 'rvv_dt.c VMAXTU'},
            '__riscv_vle8_v_i8m8': {'instruction': 'vle8.v', 'coq': 'defined lanes = sublist 0 vl L; tail existential (tail-agnostic)', 'difftest': 'rvv_dt.c VLE8'},
            '__riscv_vle8_v_i8m1 (vl=1)': {'instruction': 'vle8.v', 'coq': 'lane 0 = x; tail existential', 'difftest': 'rvv_dt.c VLE8M1'},
            '__riscv_vmv_x_s_i8m1_i8': {'instruction': 'vmv.x.s', 'coq': 'Znth 0 B 0', 'difftest': 'rvv_dt.c VMVXS'},
            '__riscv_vredmax_vs_i8m8_i8m1': {'instruction': 'vredmax.vs', 'coq': 'lane 0 = rmax_fold (Znth 0 B 0) (sublist 0 vl V); tail existential', 'difftest': 'rvv_dt.c REDMAX'},
        },
    },
    'difftest_harness': ['proof/difftest/neon_dt.c', 'proof/difftest/rvv_dt.c', 'proof/lib/difftest.py'],
}
json.dump(d, open(p, 'w'), indent=1)
open(p, 'a').write('\n')

m = open('dev/mkledger.py').read()
if 'intrinsic_contract_libraries' not in m:
    m = m.replace("ledger.update(json.load(open('dev/ledger_static.json')))", "ledger.update(json.load(open('dev/ledger_static.json')))\n"
                  "lib = ledger['intrinsic_contract_libraries']\n"
                  "for isa in ('neon', 'rvv'):\n"
                  "    lib[isa]['files'] = [{'path': f, 'sha256': gates.sha_file(P / f)} for f in lib[isa]['files']]\n"
                  "lib['difftest_harness'] = [{'path': f, 'sha256': gates.sha_file(P / f)} for f in lib['difftest_harness']]")
    open('dev/mkledger.py', 'w').write(m)
