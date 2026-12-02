#!/usr/bin/env python3
from paths import PKG
from pathlib import Path
import sys
v=int(sys.argv[1]);neon,rvv,out=map(Path,sys.argv[2:5]);out.mkdir(parents=True,exist_ok=True)
header='''#define XNN_OOB_READS
typedef unsigned long long size_t;
typedef unsigned char uint8_t;
struct xnn_qu8_f32_cvt_params { struct { int zero_point; float scale; } scalar; };
/*@ Import Coq Require Import VektoRvv.RvvModel C34.Model C34.NeonLane C34.Observation */
/*@ Extern Coq (vsl0_ok : Z -> (Z -> Z) -> Prop)
 (UCharArray::full : Z -> Z -> list Z -> Assertion)
 (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
 (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
 (cvt_neon_rel : Z -> list Z -> Z -> fp32 -> list fp32 -> Prop)
 (cvt_values : Z -> list Z -> Z -> fp32 -> list fp32)
 (prefix_related : Z -> list fp32 -> list fp32 -> Prop)
 (comparison_result : Z -> list fp32 -> list fp32 -> Z -> Prop)
 (outputs_related : Z -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c34_array.strategies" */
/*@ include strategies "c34_compare_array.strategies" */
'''
decls=[]
for name,file in [('test_neon',neon),('test_rvv',rvv)]:
 s=file.read_text();s=s[s.index('void '+name+'('):];end=s.index('*/')+2
 # The exact proved declarations/specifications are the only callee contracts.
 decls.append(s[:end]+';\n')
(out/'kernel.c').write_text(header+'\n'.join(decls)+(PKG/'spec/compare.c').read_text()+'\n'+(PKG/'spec.c').read_text().replace('E1_RVV_MAXVL',str(v//4)))
