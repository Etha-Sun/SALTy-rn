#!/usr/bin/env python3
from pathlib import Path
import argparse
p=argparse.ArgumentParser();p.add_argument('--vlen',type=int,required=True);p.add_argument('--neon',type=Path,required=True);p.add_argument('--rvv',type=Path,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
a.out.mkdir(parents=True,exist_ok=False);PKG=Path(__file__).resolve().parents[1]
prefix='''typedef unsigned long long size_t;
struct xnn_f32_default_params { char unused; };
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C28.Model */
/*@ Import Coq Require Import C28.Observation */
/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop)
 (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
 (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
 (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (cm_len : Z -> list fp32 -> list fp32 -> Prop)
 (fp_eqv : list fp32 -> list fp32 -> Prop)
 (cm_piece : Z -> Z -> Z -> Z -> list fp32 -> list fp32 -> list fp32)
 (prefix_related : Z -> list fp32 -> list fp32 -> Prop)
 (comparison_result : Z -> list fp32 -> list fp32 -> Z -> Prop)
 (outputs_related : Z -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c28_array.strategies" */
/*@ include strategies "c28_compare_array.strategies" */
'''
decls=[]
for name,unit in [('test_neon',a.neon),('test_rvv',a.rvv)]:
 s=unit.read_text();s=s[s.index('void '+name+'('):];end=s.index('*/')+2
 assert s[s.index('/*@'):end].startswith('/*@ With')
 decls.append(s[:end]+';\n')
(a.out/'kernel.c').write_text(prefix+'\n'.join(decls)+(PKG/'spec/compare.c').read_text()+'\n'+(PKG/'spec.c').read_text().replace('E1_RVV_MAXVL',str(a.vlen//16)))
