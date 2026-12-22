#!/usr/bin/env python3
"""Extract verbatim callee contracts for a QCP composition theorem."""
import argparse
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('--neon',type=Path,required=True);p.add_argument('--rvv',type=Path,required=True)
p.add_argument('--vlen',type=int,choices=[128,256,512],required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False)
prefix='''#define XNN_OOB_READS
typedef unsigned long long size_t;
struct xnn_f32_lrelu_params { struct { float slope; } scalar; };
/*@ Import Coq Require Import C27.Model */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C27.Observation */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (vsl_ok : Z -> (Z -> Z) -> Prop)
 (lrelu_values : fp32 -> list fp32 -> list fp32)
 (lrelu_related : Z -> fp32 -> list fp32 -> list fp32 -> Prop)
 (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
 (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
 (prefix_related : Z -> list fp32 -> list fp32 -> Prop)
 (comparison_result : Z -> list fp32 -> list fp32 -> Z -> Prop)
 (outputs_related : Z -> list fp32 -> list fp32 -> Prop)
 (sublist : {A} -> Z -> Z -> list A -> list A) */
/*@ include strategies "c14_array.strategies" */
/*@ include strategies "c27_compare_array.strategies" */
'''
decls=[]
for side,path in [('neon',a.neon),('rvv',a.rvv)]:
    t=path.read_text();t=t[t.index('void test_'+side+'('):];end=t.index('*/')+2
    ann=t[t.index('/*@'):end]
    assert ann==((path.parent/'contract.txt').read_text().rstrip())
    decls.append(t[:end]+';\n')
(a.out/'kernel.c').write_text(prefix+'\n'.join(decls)+(PKG/'spec/compare.c').read_text()+'\n'+(PKG/'spec.c').read_text().replace('E1_RVV_MAXVL',str(a.vlen//4)))
