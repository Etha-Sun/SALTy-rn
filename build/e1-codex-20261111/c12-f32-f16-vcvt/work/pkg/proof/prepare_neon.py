#!/usr/bin/env python3
"""Generate parser declarations mechanically from pinned library signatures, then preprocess unchanged A."""
import pathlib,re,json,subprocess,shutil,os
P=pathlib.Path(__file__).resolve().parents[1];L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path'])
def generate(out):
 D=pathlib.Path(out).resolve();D.mkdir(parents=True,exist_ok=True)
 header=(L/'neon/neon_contracts.h').read_text();types=(L/'neon/neon_types.h').read_text()
 # No semantic contracts: these are declaration-only parser signatures for the rule tool.
 decls=[];seen=set()
 used=set(re.findall(r"\b(v\w+)\s*\(",(P/"impl/f32-f16-vcvt.A-neon.c").read_text()))
 for m in re.finditer(r'void qcpo_(\w+)\(([^\n]*?)\) /\*@',header):
  name,args=m.groups()
  if name not in used:continue
  if name in seen:continue
  seen.add(name);argv=args.split(', ')
  if '*qcp_r' in argv[0]:
   ret=argv.pop(0).split('*')[0].strip();params=[]
  else:ret='void';params=[]
  for arg in argv:
   if '_t *' in arg and not any(s in arg for s in ['int8_t','uint8_t','int16_t','uint16_t','int32_t','uint32_t']):
    arg=arg.replace('const ','').replace('*','')
   params.append(arg)
  decls.append(ret+' '+name+'('+', '.join(params)+');')
 (D/'parse.h').write_text(types+'\n'+'\n'.join(decls)+'\n#define UINT32_C(x) x##U\n#define UINT16_C(x) x\n#define NULL 0\nvoid qcp_assert(int c);\n#define assert(x) qcp_assert(x)\n')
 unit='#include "parse.h"\n#include "'+str(P/'impl/f32-f16-vcvt.A-neon.c')+'"\n'
 (D/'unit.c').write_text(unit)
 cmd=[json.loads((P/'ledger.json').read_text())['host_tools']['gcc'],'-E','-P','-CC','-nostdinc','-I',str(D),str(D/'unit.c'),'-o',str(D/'unit.i')]
 r=subprocess.run(cmd,capture_output=True,text=True,timeout=120);(D/'preprocess.log').write_text(r.stdout+r.stderr);assert r.returncode==0,r.stderr
 return D/'unit.i'
if __name__=='__main__':
 import argparse
 ap=argparse.ArgumentParser();ap.add_argument('--out-dir',required=True);a=ap.parse_args();generate(a.out_dir)
