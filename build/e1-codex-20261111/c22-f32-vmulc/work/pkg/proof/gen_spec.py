import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--neon',type=Path,required=True);p.add_argument('--rvv',type=Path,required=True);p.add_argument('--vlen',type=int,required=True);p.add_argument('--out',type=Path,required=True);a=p.parse_args()
pkg=Path(__file__).resolve().parents[1];a.out.mkdir(parents=True,exist_ok=False)
def decl(file,name):
 text=file.read_text();text=text[text.index('void '+name+'('):];return text[:text.index('{')].strip()+';\n'
header='''typedef unsigned long long size_t;
struct xnn_f32_default_params { char nothing; };
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C22.Model */
/*@ Import Coq Require Import C22.Observation */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
  (FloatArray::undef_full : Z -> Z -> Assertion)
  (mul_values : Z -> list fp32 -> fp32 -> list fp32)
  (mul_related : Z -> list fp32 -> fp32 -> list fp32 -> Prop)
  (outputs_related : Z -> list fp32 -> list fp32 -> Prop)
  (same_bits : fp32 -> fp32 -> Prop)
  (singleton32 : fp32 -> list fp32)
  (vsl_ok : Z -> (Z -> Z) -> Prop) */
/*@ include strategies "c14_array.strategies" */
/*@ include strategies "scalar.strategies" */
'''
spec=(pkg/'spec.c').read_text().replace('VLMAX',str(a.vlen//4))
(a.out/'kernel.c').write_text(header+decl(a.neon,'test_neon')+decl(a.rvv,'test_rvv')+spec)
