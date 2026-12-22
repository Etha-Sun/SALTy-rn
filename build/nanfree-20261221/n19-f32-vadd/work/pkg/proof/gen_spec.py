#!/usr/bin/env python3
from pathlib import Path
import sys
PKG=Path(__file__).resolve().parents[1]
vlen, neon, rvv, out=int(sys.argv[1]),Path(sys.argv[2]),Path(sys.argv[3]),Path(sys.argv[4])
assert vlen in (128,256,512)
out.mkdir(parents=True,exist_ok=False)
prefix='''typedef unsigned long long size_t;
struct xnn_f32_default_params { char unused; };
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C19.Model */
/*@ Import Coq Require Import C19.Arithmetic */
/*@ Import Coq Require Import C19.Observation */
/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop)
  (FloatArray::missing_i : Z -> Z -> Z -> Z -> list fp32 -> Assertion)
  (FloatArray::seg : Z -> Z -> Z -> list fp32 -> Assertion)
  (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
  (FloatArray::undef_full : Z -> Z -> Assertion)
  (add_len_ok : Z -> list fp32 -> list fp32 -> Prop)
  (add_related : Z -> list fp32 -> list fp32 -> list fp32 -> Prop)
  (add_values : Z -> list fp32 -> list fp32 -> list fp32)
  (prefix_related : Z -> list fp32 -> list fp32 -> Prop)
  (comparison_result : Z -> list fp32 -> list fp32 -> Z -> Prop)
  (outputs_related : Z -> list fp32 -> list fp32 -> Prop) */
/*@ include strategies "c19_array.strategies" */
/*@ include strategies "c19_compare_array.strategies" */
'''
decls=[]
for name,unit in [('test_neon',neon),('test_rvv',rvv)]:
 s=unit.read_text();s=s[s.index('void '+name+'('):]
 i=s.index('*/')+2
 decl=s[:i]+';\n'
 contract=s[s.index('/*@'):i]
 assert contract.strip().startswith('/*@ With')
 decls.append(decl)
(out/'kernel.c').write_text(prefix+'\n'.join(decls)+(PKG/'spec/compare.c').read_text()+'\n'+(PKG/'spec.c').read_text().replace('E1_RVV_MAXVL',str(vlen//8)))
print('spec unit',vlen,'with verbatim callee contracts')
