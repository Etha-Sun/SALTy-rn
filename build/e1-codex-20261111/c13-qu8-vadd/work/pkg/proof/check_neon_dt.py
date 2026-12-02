#!/usr/bin/env python3
"""Rerun the sealed native NEON harness for precisely the 25 used operations.
Checker calls are derived from the pinned provider signatures and register sizes;
no intrinsic semantics are redefined. Coq evaluates NeonLib's actual functions.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6/neon'
TOOLS=REPO/'research/sol-pipeline-comparison-20261030/tools';ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def zl(xs):return '['+';'.join(map(str,xs))+']'
def main():
 p=argparse.ArgumentParser();p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=32)
 a=p.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);cd=rd/'coq';cd.mkdir(exist_ok=True)
 st={'argv':[sys.executable]+sys.argv,'jobs':a.jobs,'commands':[],'counts':{},'passed':False};rc=1;start=time.time()
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'local-cache'))
 def run(cmd,name,timeout=600,expected=0):
  cmd=list(map(str,cmd));t=time.time()
  r=subprocess.run(cmd,cwd=cd,capture_output=True,text=True,timeout=timeout,preexec_fn=limit,env=env)
  (rd/(name+'.out')).write_text(r.stdout);(rd/(name+'.err')).write_text(r.stderr)
  st['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t,'expected_rc':expected});assert r.returncode==expected,name
  return r.stdout
 try:
  src=(PKG/'impl/qu8-vadd-minmax.A-neon.c').read_text();src=re.sub(r'/\*.*?\*/|//[^\n]*',' ',src,flags=re.S)
  names=sorted(set(re.findall(r'\b(v\w+)\s*\(',src)));assert len(names)==25
  hdr=(LIB/'neon_contracts.h').read_text()
  dims={n:int(k) for k,n in re.findall(r'typedef struct \w+ \{ unsigned (?:int|short|char) s\[(\d+)\]; \} (\w+);',(LIB/'neon_types.h').read_text())}
  for opt in ['O0','O2']:
   run([TOOLS/'ziglang/zig','cc','-target','aarch64-linux-musl','-'+opt,'-static','-ffp-contract=off',LIB/'difftest/neon_dt.c','-o',rd/opt],'build-'+opt)
  def parse(s):
   lines=s.splitlines();assert lines[0]=='FPCR 0'
   rows=[]
   for line in lines[1:]:
    if not line.strip():continue
    before,after=line.split(' |');tokens=before.split()
    rows.append((int(tokens[1]),list(map(int,tokens[2:])),list(map(int,after.split()))))
   assert rows;return rows
  data={};negative=[]
  for name in names:
   o0=parse(run([TOOLS/'qemu-aarch64-static',rd/'O0','700',name],name+'-O0'))
   o2=parse(run([TOOLS/'qemu-aarch64-static',rd/'O2','700',name],name+'-O2'))
   assert len(o0)==len(o2)
   rows=[]
   for (imm,i,v0),(imm2,i2,v2) in zip(o0,o2):assert (imm,i)==(imm2,i2);rows.append((imm,i,v0,v2))
   data[name]=rows;st['counts'][name]=len(rows)
   assert 'n_'+name+'(' in hdr,'named model not present in contract: '+name
   args=re.search(r'void qcpo_'+name+r'\(([^)]*)\)',hdr)[1].split(',')
   args=[s.strip() for s in args]
   if name=='vld1_u8':
    call='n_vld1_u8 (win_get (hd 0 i) 8 (tl i))'
   elif name.startswith('vst1'):
    width=8 if name=='vst1_u8' else 4 if name.endswith('u32') else 2 if name.endswith('u16') else 1
    call='n_'+name+' (tl i)'+(' imm' if 'lane' in name else '')
    call=f'repeat 85 (Z.to_nat (hd 0 i)) ++ ({call}) ++ repeat 85 (Z.to_nat (24-hd 0 i-{width}))'
   else:
    call='n_'+name;pos=0
    for arg in args:
     if 'qcp_r' in arg:continue
     parts=re.findall(r'\w+',arg);ty=parts[1] if parts[0]=='const' else parts[0]
     if name=='vext_u8' and ty=='int':call+=' imm';continue
     n=dims.get(ty,1)
     call+=f' (firstn {n} (skipn {pos} i))' if ty in dims else f' (hd 0 (skipn {pos} i))'
     pos+=n
   tuples=['('+str(imm)+','+zl(i)+','+zl(v0)+','+zl(v2)+')' for imm,i,v0,v2 in rows]
   text='''From Coq Require Import ZArith List Bool.
From NeonLib Require Import NeonLib.
Import ListNotations. Local Open Scope Z_scope.
'''+f'Definition expected (imm:Z) (i:list Z) : list Z := {call}.\n'
   text+='Definition cases : list (Z * list Z * list Z * list Z) := ['+';'.join(tuples)+'].\n'
   text+='Definition check c := let \'(imm,i,a,b) := c in leqb a (expected imm i) && leqb b (expected imm i).\n'
   text+='Lemma checked : forallb check cases=true. Proof. vm_compute. reflexivity. Qed.\nPrint Assumptions checked.\n'
   (cd/('Dt_'+name+'.v')).write_text(text)
   if name in ('vqmovn_s32','vqmovun_s16'):
    imm,i,v0,v2=rows[0];wrong=list(v0);wrong[0]^=1
    row='('+str(imm)+','+zl(i)+','+zl(wrong)+','+zl(v2)+')'
    nf='Neg_'+name+'.v';(cd/nf).write_text(text.replace(tuples[0],row,1));negative.append(nf)
  shutil.copyfile(LIB/'NeonLib.v',cd/'NeonLib.v')
  flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  def coq(f):run([ENV]+flags+['-Q',cd,'NeonLib',cd/f],f,900)
  coq('NeonLib.v')
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(coq,['Dt_'+n+'.v' for n in names]))
  st['negative_controls']=[]
  for nf in negative:
   run([ENV]+flags+['-Q',cd,'NeonLib',cd/nf],nf,900,expected=1)
   err=(rd/(nf+'.err')).read_text()
   assert 'Unable to unify' in err and 'true' in err and 'false' in err
   st['negative_controls'].append(nf)
  assert len(negative)==2
  st['passed']=True;rc=0
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
