#!/usr/bin/env python3
from pathlib import Path
import argparse,re
ap=argparse.ArgumentParser();ap.add_argument('--vlen',type=int,required=True);ap.add_argument('--neon',type=Path,required=True);ap.add_argument('--rvv',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=False)
pkg=Path(__file__).resolve().parents[1]
prefix='''typedef unsigned long long size_t;
typedef unsigned char uint8_t;
struct xnn_u8_minmax_params { struct { unsigned int min; unsigned int max; } scalar; };
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C30.Spec */
/*@ Import Coq Require Import C30.Witness */
/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop)
(c30_bytes : list Z -> Prop)
(c30_prefix : Z -> Z -> Z -> list Z -> list Z)
(c30_minvl : Z -> Z -> Z)
(c30_zeros : list Z)
(UCharArray::full : Z -> Z -> list Z -> Assertion)
(UCharArray::undef_full : Z -> Z -> Assertion)
(UCharArray::seg : Z -> Z -> Z -> list Z -> Assertion)
(UCharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion) */
/*@ include strategies "c30_compare_array.strategies" */
/*@ include strategies "c30_array.strategies" */
'''
decls=[]
for name,unit in [('test_neon',a.neon),('test_rvv',a.rvv)]:
 s=unit.read_text();s=s[s.index('void '+name+'('):];s=s[:s.index('*/')+2]
 contract=s[s.index('/*@'):]
 assert contract==(unit.parent/'contract.txt').read_text().rstrip()
 decls.append(s+';\n')
(a.out/'kernel.c').write_text(prefix+'\n'.join(decls)+(pkg/'spec/compare.c').read_text()+'\n'+(pkg/'spec.c').read_text().replace('E1_VLEN',str(a.vlen))+'\n'+(pkg/'spec/witness.c').read_text().replace('E1_VLEN',str(a.vlen)))
