#!/usr/bin/env python3
"""gen_spec.py <spec.c> <rvv-unit-dir> <x86-unit-dir> <vlen> <out-dir>
Builds the spec unit: `equivalent` (the text of spec.c, VLMAX_E8M1 replaced by the number of byte lanes of the VLEN) calls the x86
kernel and the RVV kernel (both declared with exactly the contracts that were proved for their unit files) on the same weights and
bias and separate outputs; the observation relation is the postcondition."""
import sys
from pathlib import Path

spec_c, rvv_dir, x86_dir, vlen, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]), Path(sys.argv[5])
KR = 'xnn_x8_packw_gemm_goi_ukernel_x8c8__rvv'
KX = 'xnn_x8_packw_gemm_goi_ukernel_x8c8__avx2'


def decl(unit_dir, name):
    """the kernel declaration with its contract (no body), exactly as in the proved unit file"""
    t = (unit_dir / 'unit.c').read_text()
    i = t.index('void ' + name + '(')
    j = t.index('/*@ With', i)
    k = t.index('*/', j) + 2
    return t[i:j].rstrip() + '\n' + t[j:k] + ';\n'


N = vlen // 8
imports = ('/*@ Import Coq Require Import PackwRef.PackwRef */\n/*@ Import Coq Require Import PackwRef.PackwK */\n'
           '/*@ Import Coq Require Import VektoRvv.RvvModel */\n/*@ Import Coq Require Import VektoSpec.observation */\n')
externs = ('/*@ Extern Coq (bnd_ok : list Z -> list Z -> list Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> Prop)\n'
           '               (pack_refh : Z -> Z -> Z -> Z -> list Z -> Z -> list Z -> list Z -> list Z)\n'
           '               (bias_flag : Z -> Z -> Prop)\n'
           '               (vsl_ok : Z -> (Z -> Z) -> Prop)\n'
           '               (outputs_related : list Z -> list Z -> Prop) */\n')
prefix = (imports + externs + 'typedef unsigned long long size_t;\ntypedef unsigned long long uintptr_t;\ntypedef signed char int8_t;\n'
          'typedef unsigned int uint32_t;\n')
sc = spec_c.read_text()
assert sc.count('void equivalent(') == 1
spec = sc[sc.index('void equivalent('):].replace('VLMAX_E8M1', str(N))
assert 'VLMAX' not in spec
out.mkdir(parents=True, exist_ok=True)
(out / 'unit.c').write_text(prefix + '\n' + decl(x86_dir, KX) + '\n' + decl(rvv_dir, KR) + '\n' + spec)
(out / 'layout').mkdir(exist_ok=True)
(out / 'layout/Layout.v').write_text('From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\n'
                                     'Local Open Scope string_scope.\nLocal Open Scope sac.\n')
print(out / 'unit.c')
