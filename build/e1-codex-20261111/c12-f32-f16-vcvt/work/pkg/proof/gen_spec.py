#!/usr/bin/env python3
"""Extract exact proved callee contracts, then compose the executable wrapper."""
import pathlib,json,re,subprocess
from gen_neon_kernel import generate as gn
from gen_rvv_kernel import generate as gr
P=pathlib.Path(__file__).resolve().parents[1]
def declaration(text,name):
 start=text.index('void '+name+'(');end=text.index('*/',start)+2
 return text[start:end]+';\n'
def generate(out,vlen):
 out=pathlib.Path(out);out.mkdir(parents=True,exist_ok=True)
 gn(out/'neon-source');gr(vlen,out/'rvv-source')
 a=declaration((out/'neon-source/unit.c').read_text(),'test_neon');b=declaration((out/'rvv-source/unit.c').read_text(),'test_rvv')
 (out/'callees.h').write_text(a+'\n'+b)
 header='''typedef unsigned long long size_t;
typedef unsigned short uint16_t;
/*@ Import Coq Require Import NeonLib.NeonLib VektoRvv.RvvModel C12.KernelModel C12.SpecMemory */
/*@ Extern Coq (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::mixed_full : Z -> Z -> list (option fp32) -> Assertion)
 (UShortArray::full : Z -> Z -> list Z -> Assertion)
 (UShortArray::undef_full : Z -> Z -> Assertion)
 (some_pre : list fp32 -> Z -> list (option fp32)) (c12_padding : list (option fp32))
 (c12_amap : list fp32 -> list Z) (c12_bmap : list fp32 -> list Z)
 (c12_no_nan : list fp32 -> Prop)
 (vsl_ok : Z -> (Z -> Z) -> Prop) */
/*@ include strategies "c12_arrays.strategies" */
'''
 spec=(P/'spec.c').read_text().replace('@CAP@',str(vlen//4))
 (out/'unit.c').write_text(header+a+b+(P/'compare.c').read_text()+'\n'+spec)
 return out/'unit.c'
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--out-dir',required=True);ap.add_argument('--vlen',type=int,default=128);x=ap.parse_args();print(generate(x.out_dir,x.vlen))
