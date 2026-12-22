#!/usr/bin/env python3
"""Compose the exact proved kernel contracts; assert identical output lists."""
import argparse,re
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--neon',type=Path,required=True);p.add_argument('--rvv',type=Path,required=True);p.add_argument('--out',type=Path,required=True);p.add_argument('--vlen',type=int,required=True);a=p.parse_args();a.out.mkdir(parents=True,exist_ok=False)
def decl(path,name):
 s=path.read_text();start=s.index('void '+name+'(');end=s.index('*/',s.index('/*@ With',start))+2
 return s[start:end]+';\n'
head='''/*@ Import Coq Require Import C24.Model */
/*@ Import Coq Require Import VektoRvv.RvvModel */
/*@ Import Coq Require Import C24.Observation */
/*@ Extern Coq (sqrt_values : Z -> list fp32 -> list fp32)
 (sqrt_related : Z -> list fp32 -> list fp32 -> Prop) (outputs_related : Z -> list fp32 -> list fp32 -> Prop) (vsl_ok : Z -> (Z -> Z) -> Prop)
 (FloatArray::full : Z -> Z -> list fp32 -> Assertion)
 (FloatArray::undef_full : Z -> Z -> Assertion)
 (UIntArray::full : Z -> Z -> list Z -> Assertion)
 (UIntArray::undef_full : Z -> Z -> Assertion) */
typedef unsigned long long size_t;
struct xnn_f32_default_params { char unused; };
#define NULL ((void*)0)
/*@ include strategies "c19_array.strategies" */
'''
body=(Path(__file__).resolve().parents[1]/'spec.c').read_text().replace('E1_RVV_MAXVL',str(a.vlen//4))
(a.out/'kernel.c').write_text(head+decl(a.neon,'test_neon')+decl(a.rvv,'test_rvv')+body)
