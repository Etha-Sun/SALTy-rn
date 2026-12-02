#!/usr/bin/env python3
"""Cross-check the spec's pure Require, a closed Coq witness and native bytes."""
import argparse
import ast
import json
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean');ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def main():
 p=argparse.ArgumentParser();p.add_argument('--models-dir',type=Path,required=True);p.add_argument('--replay-dir',type=Path,required=True)
 p.add_argument('--spec-units',type=Path,nargs=3,required=True);p.add_argument('--run-dir',type=Path,required=True)
 a=p.parse_args();rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True);m=a.models_dir.resolve();rc=1;start=time.time()
 st={'argv':[sys.executable]+sys.argv,'commands':[],'pure_conjuncts':{},'passed':False}
 try:
  source=PKG/'spec/SpecWitness.v';shutil.copyfile(source,rd/source.name)
  flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
  cmd=list(map(str,[ENV]+flags+['-Q',m/'neon','NeonLib','-Q',m/'rvv','VektoRvv','-Q',m/'spec','C13','-Q',rd,'C13Witness',rd/source.name]))
  t=time.time();r=subprocess.run(cmd,capture_output=True,text=True,timeout=180,preexec_fn=limit)
  log=r.stdout+r.stderr;(rd/'SpecWitness.log').write_text(log)
  st['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t})
  assert r.returncode==0 and log.count('Closed under the global context')==2
  coq=source.read_text()
  assert 'WA : list Z := repeat 0 9.' in coq and 'WB : list Z := repeat 0 9.' in coq
  assert 'WOUT : list Z := [0;0].' in coq
  assert 'c13_values 2 1 0 1048576 1048576 20 0 0 255 WA WB=WOUT.' in coq
  vals={'n':2,'input_a':4096,'input_b':8192,'left':16384,'right':32768,'params':65536,
        'Az':1,'Bz':0,'Ma':1048576,'Mb':1048576,'Sh':20,'Bias':-524288,'Oz':0,'Lo':0,'Hi':255}
  allowed=(ast.Expression,ast.BinOp,ast.UnaryOp,ast.Compare,ast.Constant,ast.Add,ast.Sub,ast.Mult,ast.USub,ast.UAdd,
           ast.Eq,ast.NotEq,ast.Lt,ast.LtE,ast.Gt,ast.GtE,ast.Load)
  for V,path in zip((128,256,512),a.spec_units):
   s=path.read_text();decl=s[s.index('int equivalent('):];req=decl.split(' Require ',1)[1].split(' Ensure ',1)[0]
   pure=req.split('UCharArray::full',1)[0].strip().removesuffix('&&').strip()
   checks=[]
   for raw in pure.split('&&'):
    q=raw.strip();q=re.sub(r'Zlength\(([AB])\)','9',q)
    assert 'vsl_ok' not in q or q==f'vsl_ok({V//4},vf)'
    q=q.replace(f'vsl_ok({V//4},vf)','1==1')
    q=re.sub(r'\b[A-Za-z_]\w*\b',lambda x:str(vals[x[0]]),q)
    tree=ast.parse(q,mode='eval');assert all(isinstance(x,allowed) for x in ast.walk(tree))
    assert eval(compile(tree,'<witness>','eval'),{'__builtins__':{}},{}) is True,raw
    checks.append(raw.strip())
   st['pure_conjuncts'][str(V)]=checks
  replay=json.loads((a.replay_dir/'status.json').read_text());assert replay['replay_passed']
  expected={'n':2,'readable':9,'a':[0,0],'b':[0,0],'out':[0,0],
    **{k:vals[k] for k in ['Az','Bz','Ma','Mb','Sh','Bias','Oz','Lo','Hi']}}
  assert replay['spec_witness']==expected
  line='witness n=2 readable=9 a=0,0 b=0,0 out=0,0 gold=0,0'
  native=['A.out','A-lowered.out','A-full.out']
  native += [f'{n}-{V}-tail{tail}.out' for n in ('Bfix','Bfix-lowered') for V in (128,256,512) for tail in (0,1)]
  assert all(line in (a.replay_dir/f).read_text() for f in native)
  st['native_witness_files']=native;st['witness']=expected;st['passed']=True;rc=0
 except Exception as e:st['error']=str(e)
 finally:
  st['rc']=rc;st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return rc
if __name__=='__main__':sys.exit(main())
