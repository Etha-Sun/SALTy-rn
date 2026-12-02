#!/usr/bin/env python3
"""Exact callee contracts, mutation controls and ordinary C token preservation."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import time
import contract_eq as C
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def uncomment(s):return re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S)
def body(s,name):
 s=uncomment(s);m=re.search(r'\b(?:void|int)\s+'+name+r'\s*\(',s);assert m
 i=s.index('{',m.end());depth=0
 for j in range(i,len(s)):
  if s[j]=='{':depth+=1
  elif s[j]=='}':
   depth-=1
   if depth==0:return s[m.start():j+1]
 raise ValueError('missing function end')
def tokens(s):return C.norm(uncomment(s))
def main():
 p=argparse.ArgumentParser();p.add_argument('--neon-unit',type=Path,required=True);p.add_argument('--rvv-unit',type=Path,required=True)
 p.add_argument('--spec-unit',type=Path,required=True);p.add_argument('--vlen',type=int,required=True);p.add_argument('--run-dir',type=Path,required=True)
 a=p.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);start=time.time()
 st={'argv':[sys.executable]+sys.argv,'commands':[],'checks':[],'passed':False};rc=1
 def gate(name,ok,detail=None):
  st['checks'].append({'name':name,'ok':bool(ok),'detail':detail});assert ok,name+': '+str(detail)
 def cpp(source,dest):
  cmd=['gcc','-E','-P','-CC','-x','c',str(source),'-o',str(dest)];t=time.time()
  r=subprocess.run(cmd,capture_output=True,text=True,timeout=60)
  st['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t});gate('cpp '+source.name,r.returncode==0,r.stderr[-300:])
 try:
  spec=a.spec_unit.read_text();contracts={}
  prefix='#define assert(x) ((void)0)\n#define NULL ((void*)0)\n#define XNN_OOB_READS\n#define __RISCV_VXRM_RDN 2\n'
  for side,unit,source,header in [
   ('neon',a.neon_unit,PKG/'proof/lowered/neon-preprocessed/input.normalized.c',LIB/'neon/neon_contracts.h'),
   ('rvv',a.rvv_unit,PKG/'proof/lowered/rvv-fixed/qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c',LIB/f'rvv/rvv_contracts_vlen{a.vlen}.h')]:
   name='test_'+side;actual=unit.read_text();ck,tk=C.extract(actual,name);cs,ts=C.extract(spec,name)
   gate(side+' signature and With/Require/Ensure equal',C.equal(ck,cs) and tk=='{' and ts==';')
   contracts[side]=ck
   count=0
   for text,other in [(actual,cs),(spec,ck)]:
    for label,mut in C.mutants(text,name):
     count+=1
     try:detected=not C.equal(C.extract(mut,name)[0],other)
     except ValueError:detected=True
     gate(side+' rejects '+label,detected)
   gate(side+' twelve independent mutations',count==12,count)
   ws=C.whitespace_variant(spec,name)
   gate(side+' accepts whitespace-only positive control',ws!=spec and C.equal(C.extract(ws,name)[0],ck))
   ref=rd/(side+'-reference.c');ref.write_text(prefix+body(source.read_text(),name));flat=rd/(side+'-reference.i');cpp(ref,flat)
   actual_body=body(actual,name);frozen_body=body(flat.read_text(),name)
   gate(side+' complete ordinary C tokens preserved',tokens(actual_body)==tokens(frozen_body))
   st[side+'_ordinary_tokens_sha256']=hashlib.sha256(tokens(actual_body).encode()).hexdigest()
   provider=rd/(side+'-provider.i');cpp(header,provider);library=provider.read_text()
   calls=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',actual_body));calls-={name,'if','while','for','switch','sizeof','_Alignof'}
   gate(side+' complete call set stays in intrinsic provider',all(n.startswith(('qcpo_','qcp_copy_','qcp_p_','__riscv_')) for n in calls),sorted(calls))
   for n in sorted(calls):
    ca,ta=C.extract(actual,n);cl,tl=C.extract(library,n)
    gate(side+' reviewed provider '+n,C.equal(ca,cl) and ta==tl==';')
   st[side+'_call_closure']=sorted(calls)
   st[side+'_unit_sha256']=sha(unit)
  gate('two kernel contracts share exactly one domain and observation',C.equal(contracts['neon'].replace('test_neon','test_rvv'),contracts['rvv']))
  st['passed']=True;rc=0
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
