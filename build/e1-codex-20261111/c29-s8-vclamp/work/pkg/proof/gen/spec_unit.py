#!/usr/bin/env python3
from pathlib import Path
import argparse,re
ap=argparse.ArgumentParser();ap.add_argument('--vlen',type=int,required=True);ap.add_argument('--neon',type=Path,required=True);ap.add_argument('--rvv',type=Path,required=True);ap.add_argument('--out',type=Path,required=True);a=ap.parse_args();a.out.mkdir(parents=True,exist_ok=False)
pkg=Path(__file__).resolve().parents[2]
prefix='''typedef unsigned long long size_t;
typedef signed char int8_t;
struct xnn_s8_minmax_params { struct { int min; int max; } scalar; };
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C29.ClampSpec */
/*@ Import Coq Require Import C29.Witness */
/*@ Extern Coq (vsl_ok : Z -> (Z -> Z) -> Prop)
(c29_out : Z -> Z -> Z -> list Z -> list Z)
(c29_minvl : Z -> Z -> Z)
(c29_zeros : list Z)
(CharArray::full : Z -> Z -> list Z -> Assertion)
(CharArray::undef_full : Z -> Z -> Assertion)
(CharArray::seg : Z -> Z -> Z -> list Z -> Assertion)
(CharArray::missing_i : Z -> Z -> Z -> Z -> list Z -> Assertion) */
/*@ include strategies "c29_compare_array.strategies" */
'''
decls=[]
for name,unit in [('test_neon',a.neon),('test_rvv',a.rvv)]:
 s=unit.read_text();s=s[s.index('void '+name+'('):];s=s[:s.index('*/')+2]
 contract=s[s.index('/*@'):]
 assert contract==(unit.parent/'contract.txt').read_text().rstrip()
 decls.append(s+';\n')
(a.out/'kernel.c').write_text(prefix+'\n'.join(decls)+(pkg/'spec/compare.c').read_text()+'\n'+(pkg/'spec.c').read_text().replace('E1_VLEN',str(a.vlen))+'\n'+(pkg/'spec/witness.c').read_text().replace('E1_VLEN',str(a.vlen)))
