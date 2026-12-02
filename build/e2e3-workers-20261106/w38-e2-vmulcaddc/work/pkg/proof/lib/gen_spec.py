#!/usr/bin/env python3
"""gen_spec.py <spec.c> <rvv-unit-dir> <x86-unit-dir> <vlen> <out-dir>
Builds the spec unit: `equivalent` (the text of spec.c, VLMAX_E32M1 replaced by the lane count of the VLEN) calls the x86 kernel and the RVV kernel (both declared with exactly the contracts that were
proved for their unit files) on the same input and weights and separate outputs; the observation relation is the postcondition."""
import re, sys
from pathlib import Path

spec_c, rvv_dir, x86_dir, vlen, out = Path(sys.argv[1]), Path(sys.argv[2]), Path(sys.argv[3]), int(sys.argv[4]), Path(sys.argv[5])
KR = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__rvv_2x'
KX = 'xnn_f32_vmulcaddc_minmax_ukernel_c4__sse_2x'


def decl(unit_dir, name):
    """the kernel declaration with its contract (no body), exactly as in the proved unit file"""
    t = (unit_dir / 'unit.c').read_text()
    i = t.index('void ' + name + '(')
    j = t.index('/*@ With', i)
    k = t.index('*/', j) + 2
    sig, contract = t[i:j].rstrip(), t[j:k]
    return sig + '\n\n' + contract + ';\n', contract


rvv_decl, rvv_c = decl(rvv_dir, KR)
x86_decl, x86_c = decl(x86_dir, KX)


N = vlen // 32
externs = ('/*@ Extern Coq (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)\n'
           '               (FloatArray::full : Z -> Z -> list fp32 -> Assertion)\n'
           '               (FloatArray::undef_full: Z -> Z -> Assertion)\n'
           '               (vm_nn : fp32 -> Prop) (vsl_ok : Z -> (Z -> Z) -> Prop)\n'
           '               (mem_related : list (option fp32) -> list (option fp32) -> Prop)\n'
           '               (vm_final : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> list (option fp32))\n'
           '               (vx_final : list fp32 -> list fp32 -> fp32 -> fp32 -> Z -> Z -> Z -> Z -> Z -> list (option fp32)) */\n')
imports = ('/*@ Import Coq Require Import VektoRvv.RvvModel */\n/*@ Import Coq Require Import Vmc.VmcSpec */\n/*@ Import Coq Require Import Vmc.VmcX86 */\n'
           '/*@ Import Coq Require Import VmcLayoutSpec.Layout */\n')
prefix = (imports + externs +
          'typedef unsigned long long size_t;\ntypedef unsigned long long uintptr_t;\n'
          'struct xnn_f32_minmax_params { struct { float min; float max; } scalar; };\n'
          '#define XNN_OOB_READS\n#define XNN_UNPREDICTABLE(c) (c)\n#define XNN_UNLIKELY(c) (c)\n#define NULL ((void*)0)\n')
sc = spec_c.read_text()
assert sc.count('void equivalent(') == 1 and sc.count('VLMAX_E32M1') == 1 + sc[:sc.index('void equivalent(')].count('VLMAX_E32M1')
spec = sc[sc.index('void equivalent('):].replace('VLMAX_E32M1', str(N))
assert 'VLMAX' not in spec
out.mkdir(parents=True, exist_ok=True)
(out / 'unit.c').write_text(prefix + '\n' + x86_decl + '\n' + rvv_decl + '\n' + spec)
(out / 'layout').mkdir(exist_ok=True)
(out / 'layout/Layout.v').write_text('From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\n'
                                     'Local Open Scope string_scope.\nLocal Open Scope sac.\n')
print(out / 'unit.c')
