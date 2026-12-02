#!/usr/bin/env python3
"""Fresh used-operation replay using the sealed RVV native and Coq generators."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1]; REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6/rvv'
TOOLS=REPO/'research/sol-pipeline-comparison-20261030/tools'; ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def main():
 p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True)
 a=p.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
 st={'argv':[sys.executable]+sys.argv,'jobs':a.jobs,'commands':[],'profiles':{},'passed':False};start=time.time();rc=1
 env=dict(os.environ,ZIG_GLOBAL_CACHE_DIR=str(rd/'cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'local-cache'))
 def run(cmd,name,inp=None,timeout=900,expected=0):
  cmd=list(map(str,cmd));t=time.time()
  with (rd/(name+'.out')).open('w') as fo,(rd/(name+'.err')).open('w') as fe:
   fi=inp.open() if inp else None
   try:r=subprocess.run(cmd,cwd=rd,stdin=fi,stdout=fo,stderr=fe,timeout=timeout,preexec_fn=limit,env=env)
   finally:
    if fi:fi.close()
  st['commands'].append({'argv':cmd,'stdin':str(inp) if inp else None,'rc':r.returncode,'seconds':time.time()-t,'expected_rc':expected})
  assert r.returncode==expected,name
  return (rd/(name+'.out')).read_text()
 try:
  mirror=rd/'mirror/lib/rvv';shutil.copytree(LIB,mirror)
  ops=json.loads((LIB/'rvv_ops.json').read_text())['ops']
  inv={'functions':{n:{'isa':'rvv','function':n,'entries':[{'signature':e['signature']}]} for n,e in ops.items()}}
  (rd/'mirror/inventory.json').write_text(json.dumps(inv))
  sys.path.insert(0,str(mirror/'difftest'));G=importlib.import_module('gen_difftest');C=importlib.import_module('gen_coq')
  names=set()
  for source in [PKG/'proof/lowered/rvv/qu8-vadd-minmax.Bopt-rvv.lowered.c',PKG/'proof/lowered/rvv-fixed/qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c']:
   s=re.sub(r'/\*.*?\*/|//[^\n]*',' ',source.read_text(),flags=re.S)
   names.update(re.findall(r'\b((?:__riscv_|qcp_p_)\w+)\s*\(',s))
  # Lowering emits copy helpers whose contracts use the qcp_p_copy spelling.
  names.update('qcp_p_copy_'+n for n in re.findall(r'\bqcp_copy_(\w+)\s*\(',s))
  assert names<=set(G.OPS),'missing test operations: '+str(names-set(G.OPS))
  st['operations']=sorted(names)
  native=rd/'rvv-dt.c';native.write_text(G.gen_c())
  run([TOOLS/'ziglang/zig','cc','-target','riscv64-linux-musl','-mcpu=generic_rv64+m+a+f+d+c+v+zvfh','-O2','-static','-ffp-contract=off',native,'-o',rd/'rvv-dt'],'build')
  cd=rd/'coq';cd.mkdir();files=[];negative=[]
  for V in (128,256,512):
   cases=[c for c in G.make_cases(V,20261111) if c['op'] in names]
   assert {c['op'] for c in cases}==names
   inp=rd/f'cases{V}.txt';inp.write_text('\n'.join(G.case_line(c) for c in cases)+'\n')
   (rd/f'cases{V}.json').write_text(json.dumps(cases))
   cpu=f'rv64,v=true,vlen={V},vext_spec=v1.0'
   outs=[]
   for tag,q,extra in [('q72',TOOLS/'qemu-riscv64-static',''),('q11',TOOLS/'qemu-11.1.3-dl/x/usr/bin/qemu-riscv64',''),('ta1',TOOLS/'qemu-riscv64-static',',rvv_ta_all_1s=true,rvv_ma_all_1s=true')]:
    outs.append([l.split() for l in run([q,'-cpu',cpu+extra,rd/'rvv-dt'],f'{tag}-{V}',inp).splitlines()])
   assert all(len(o)==len(cases) for o in outs)
   grouped={n:[] for n in names}
   for c,*rows in zip(cases,*outs):
    n=c['op'];assert all(r[0]==n for r in rows);sh=G.OPS[n]['shape']
    k=c.get('vl',len(rows[0])-1) if sh not in ('whole','copy','vsetvl','vsetvlmax','store') else len(rows[0])-1
    assert all(r[1:1+k]==rows[0][1:1+k] for r in rows)
    grouped[n].append((c,[int(x) for x in rows[0][1:]]))
   for n,group in sorted(grouped.items()):
    cs=[c for c,o in group];os_=[o if G.OPS[n]['shape']!='vsetvl' else [o[1]] for c,o in group]
    text,count=C.op_file(n,V,cs,os_);f=cd/f'Dt{V}_{n}.v'
    f.write_text(text+'\nPrint Assumptions ok.\n');files.append(f)
    if n in ('qcp_p_vnclip_wx_i16m4','qcp_p_vsadd_vx_i16m4'):
     wrong=[list(row) for row in os_]
     index=next(i for i,c in enumerate(cs) if c['vl']>0)
     wrong[index][0]^=1
     negtext,_=C.op_file(n,V,cs,wrong);nf=cd/f'Neg{V}_{n}.v';nf.write_text(negtext);negative.append(nf)
   st['profiles'][str(V)]={'cases':len(cases),'operations':len(grouped)}
  for n in ('RvvModel.v','DiffLib.v'):shutil.copyfile(LIB/n,cd/n)
  flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  def coq(f):
   run([ENV]+flags+['-Q',cd,'VektoRvv',f],f.stem)
   assert 'Closed under the global context' in (rd/(f.stem+'.out')).read_text() or f.name in ('RvvModel.v','DiffLib.v')
  coq(cd/'RvvModel.v');coq(cd/'DiffLib.v')
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:list(pool.map(coq,files))
  st['negative_controls']=[]
  for nf in negative:
   run([ENV]+flags+['-Q',cd,'VektoRvv',nf],nf.stem,expected=1)
   err=(rd/(nf.stem+'.err')).read_text()
   assert 'Unable to unify' in err and 'true' in err and 'false' in err
   st['negative_controls'].append(nf.name)
  assert len(negative)==6
  st['passed']=True;rc=0
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
