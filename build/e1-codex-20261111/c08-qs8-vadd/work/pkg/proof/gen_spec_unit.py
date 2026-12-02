#!/usr/bin/env python3
"""Build the exact-byte comparator unit with verbatim proved callee contracts."""
import argparse,json,re
from pathlib import Path
from gen_rvv_unit import ROOT,LIB,PKG,PARAMS,RANGES,FORMALS,P
from contract_eq import _locate,extract,equal,whitespace_variant,mutants

def main():
 ap=argparse.ArgumentParser(allow_abbrev=False)
 ap.add_argument('--vlen',type=int,required=True,choices=(128,256,512))
 ap.add_argument('--neon-unit',type=Path,required=True)
 ap.add_argument('--rvv-unit',type=Path,required=True)
 ap.add_argument('--out-dir',type=Path,required=True)
 a=ap.parse_args();d=a.out_dir.resolve();d.mkdir(parents=True,exist_ok=True)
 declarations=[];originals={}
 for name,path in [('test_neon',a.neon_unit),('test_rvv',a.rvv_unit)]:
  s=path.read_text();i,j,t=_locate(s,name);assert t=='{'
  declarations.append(s[i:j]+';\n');originals[name]=s
 spec=(PKG/'spec.c').read_text()
 n=a.vlen//4
 body=spec[spec.index('int equivalent('):].replace('QS8_VLMAX',str(n))
 assert body.count('/*@ With')==1 and body.count('/*@ Inv')==1
 params=re.search(r'struct xnn_qs8_add_minmax_params \{.*?\n\};',(ROOT/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text(),re.S).group()
 pre=((LIB/f'rvv/rvv_contracts_vlen{a.vlen}.h').read_text()+'\ntypedef short int16_t; typedef long long int64_t;\n'+params+
  '\n#include "qs8_array_def.h"\n/*@ include strategies "qs8_array.strategies" */\n'
  '/*@ Import Coq Require Import C08.Qs8Spec */\n'
  '/*@ Extern Coq (qs8_list : Z -> Z -> Z -> Z -> Z -> Z -> Z -> Z -> list Z -> list Z -> list Z) */\n')
 unit=pre+'\n'.join(declarations)+body
 checks=[]
 for name,s in originals.items():
  ref=extract(s,name);assert equal(ref,extract(unit,name))
  assert equal(ref,extract(whitespace_variant(unit,name),name))
  for label,mut in mutants(unit,name):
   try:accepted=equal(ref,extract(mut,name))
   except ValueError:accepted=False
   assert not accepted,(name,label)
   checks.append({'callee':name,'mutation':label,'rejected':True})
 (d/'unit.c').write_text(unit)
 (d/'contract-equality.json').write_text(json.dumps({'exact':True,'signature_with_require_ensure':True,'mutations':checks},indent=2)+'\n')
 for f in ['qs8_array.strategies','qs8_array_def.h']:(d/f).write_bytes((PKG/'proof'/f).read_bytes())
 print(d/'unit.c')
if __name__=='__main__':main()
