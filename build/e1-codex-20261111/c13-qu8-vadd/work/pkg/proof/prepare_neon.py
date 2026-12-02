#!/usr/bin/env python3
"""Prepare a parse-only by-value declaration unit for the approved X-C rule tool.

No intrinsic contracts are defined here. Types and pointer signatures come from
the pinned unified library; the params declaration is extracted verbatim from
XNNPACK. The kernel body is appended verbatim, never rewritten by this script.
Macros select NDEBUG, omit the annotation-only XNN_OOB_READS, and preserve the
value of the branch hint. This unit is not itself a verified C program.
"""
import argparse
import json
from pathlib import Path
import re
import subprocess

PKG=Path(__file__).resolve().parents[1]
REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6/neon'
ap=argparse.ArgumentParser()
ap.add_argument('--out-dir',type=Path,default=PKG/'proof/preprocess/neon')
ap.add_argument('--normalized',type=Path,default=PKG/'proof/lowered/neon-preprocessed/input.normalized.c')
args=ap.parse_args()
OUT=args.out_dir.resolve()
OUT.mkdir(parents=True,exist_ok=True)
src=(PKG/'impl/qu8-vadd-minmax.A-neon.c').read_text()
code=re.sub(r'/\*.*?\*/|//[^\n]*',' ',src,flags=re.S)
names=sorted(set(re.findall(r'\b(v\w+)\s*\(',code)))
hdr=(LIB/'neon_contracts.h').read_text()
types=set(re.findall(r'typedef struct \w+ \{[^}]*\} (\w+);',(LIB/'neon_types.h').read_text()))
decls=[]
for name in names:
    m=re.search(r'void qcpo_'+name+r'\(([^)]*)\)',hdr)
    assert m,name
    parameters=m[1].split(','); ret='void'; params=[]
    for arg in parameters:
        arg=arg.strip()
        result=re.fullmatch(r'(\w+)\s*\*qcp_r',arg)
        vector=re.fullmatch(r'const (\w+)\s*\*(\w+)',arg)
        if result:
            ret=result[1]
        elif vector and vector[1] in types:
            params.append(vector[1]+' '+vector[2])
        else:
            params.append(arg)
    decls.append(ret+' '+name+'('+', '.join(params)+');')
xnn=(REPO/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
start=xnn.index('struct xnn_qu8_add_minmax_params {'); depth=0
for i in range(xnn.index('{',start),len(xnn)):
    depth += (xnn[i]=='{')-(xnn[i]=='}')
    if depth==0: end=xnn.index(';',i)+1; break
prelude='#include "'+str(LIB/'neon_types.h')+'"\n'
prelude+='#define assert(x) ((void)0)\n#define NULL ((void*)0)\n#define XNN_OOB_READS\n#define XNN_UNLIKELY(x) (x)\n'
unit=prelude+xnn[start:end]+'\n'+'\n'.join(decls)+'\n'+src
(OUT/'input.c').write_text(unit)
subprocess.run(['gcc','-E','-P',str(OUT/'input.c'),'-o',str(OUT/'input.i')],check=True,timeout=60)
(OUT/'declarations.json').write_text(json.dumps({'kind':'parse-only-no-contracts','intrinsics':names,'prototypes':decls},indent=2))
print(OUT/'input.i')

# Host replay takes the exact tool-generated function tokens, with native ISA types.
normalized=args.normalized.resolve()
if normalized.exists():
    text=normalized.read_text()
    body=text[text.index('void test_neon('):]
    header=normalized.parent/'qcp_neon_ptr_ops.h'
    (OUT/'host-kernel.c').write_text('#include "'+str(header)+'"\n'+body)
