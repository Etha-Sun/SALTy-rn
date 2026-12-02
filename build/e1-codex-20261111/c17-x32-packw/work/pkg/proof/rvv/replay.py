#!/usr/bin/env python3
"""Fresh complete approved-B source proof, using only packaged proof sources."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,as_completed
import argparse,hashlib,importlib.util,json,re,shutil,sys
HERE=Path(__file__).resolve().parent;PKG=HERE.parents[1]
sys.path.insert(0,str(PKG/'proof/neon'))
from replay import execute,audit_outputs
sys.path.insert(0,str(PKG/'proof'))
import coq_models,rvv_qcp,b1_audit
spec=importlib.util.spec_from_file_location('c17_rvv_layout',HERE/'layout.py');layout=importlib.util.module_from_spec(spec);spec.loader.exec_module(layout)
ROOT=coq_models.dt.ROOT

def run(rd,jobs=32):
 assert jobs==32;rd=Path(rd).resolve();rd.mkdir(parents=True,exist_ok=False)
 status=dict(jobs=32,rc=1,partial=True,whole_kernel_proved=False,rvv_source_VC_Correct=False,profiles=[])
 try:
  manifest=json.loads((HERE/'manifest.json').read_text())
  for rel,h in manifest['files'].items():assert hashlib.sha256((HERE/rel).read_bytes()).hexdigest()==h,rel
  coq_models.dt.execute=execute
  with ThreadPoolExecutor(max_workers=32)as pool:
   qm=pool.submit(rvv_qcp.run,rd/'qcp-full',jobs=32,timeout=1800)
   models=coq_models.run(rd/'models',jobs=32)
   qcp=qm.result()
  assert all(r['goals_generated']and r['vc_interface_fields']==265 for r in qcp['units'])
  status['qcp']=qcp;status['models']=dict(modules=len(models['compiled']),strategies=models['strategies_checked'])
  flags=[ROOT/'.local/qcp/env-exec.sh',*json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']]
  for sub,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('X32Packw','X32Packw'),('C17Packw','C17Packw')]:flags+=['-Q',rd/'models'/sub,logical]
  modules={}
  for source in [PKG/'proof/neon/support',HERE/'support']:
   for d in source.iterdir():
    dest=rd/'support'/d.name;shutil.copytree(d,dest);flags+=['-Q',dest,d.name]
    for p in dest.glob('*.v'):modules[d.name+'.'+p.stem]=p
  # Goals from A's original strategy interface are not dependencies of reused math.
  modules={n:p for n,p in modules.items()if p.stem!='kernel_goal'}
  def compile_source(name,p,options=None):
   txt=re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)
   assert not re.search(r'\b(?:Admitted|Axiom|Parameter)\b|\btimeout\s+\d+',txt),name
   return execute([*(flags if options is None else options),p],p.parent,name,timeout=600)
  compile_source('StructLayout',rd/'support/C17Neon/StructLayout.v');modules.pop('C17Neon.StructLayout')
  flags+=['-require-import','C17Neon.StructLayout']
  while modules:
   ready=[]
   for n,p in modules.items():
    deps=set()
    for m in re.finditer(r'From (\w+) Require (?:Import|Export)\s+([\w\s]+)\.',p.read_text()):deps|={m[1]+'.'+x for x in m[2].split()}
    if not(deps&modules.keys()):ready.append((n,p))
   assert ready,'support dependency cycle'
   with ThreadPoolExecutor(max_workers=32)as pool:
    for f in [pool.submit(compile_source,n,p)for n,p in ready]:f.result()
   for n,p in ready:del modules[n]
  def one(v):
   out=rd/f'C17Rvv{v}';out.mkdir();goal=rd/f'qcp-full/v{v}/qcp/kernel_goal.v';shutil.copy2(goal,out)
   b1=b1_audit.run([goal],out/'b1.json');layout.generate(goal,out/'StructLayout.v',v)
   f=[*flags,'-Q',out,f'C17Rvv{v}']
   compile_source('StructLayout',out/'StructLayout.v',f)
   f+=['-require-import',f'C17Rvv{v}.StructLayout']
   execute([*f,out/'kernel_goal.v'],out,'kernel-goal')
   fields=re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',goal.read_text(),re.M);assert len(fields)==265
   dest=out/'fields';shutil.copytree(HERE/f'v{v}/fields',dest);f+=['-Q',dest,f'C17RvvFields{v}']
   assert {p.stem for p in dest.glob('*.v')}=={n for n,g in fields}
   with ThreadPoolExecutor(max_workers=32)as pool:
    for fut in as_completed([pool.submit(compile_source,n,dest/(n+'.v'),f)for n,g in fields]):fut.result()
   closed=out/'Closed.v';s=f'From C17Rvv{v} Require Import kernel_goal.\nFrom C17Packw Require Import packw_strategy_proof.\n'
   s+=f'From C17RvvFields{v} Require Import '+' '.join(n for n,g in fields)+'.\nModule CheckedRvv : VC_Correct.\nInclude CheckedStrategies.\n'
   s+=''.join('Definition '+n+' := '+n+'.'+n+'.\n'for n,g in fields)+'End CheckedRvv.\n'
   s+=''.join('Print Assumptions CheckedRvv.'+n+'.\n'for n,g in fields);closed.write_text(s);compile_source('ClosedRvv',closed,f)
   return dict(vlen=v,compiled_fields=len(fields),strategies_checked=15,VC_Correct=True,goal_sha256=hashlib.sha256(goal.read_bytes()).hexdigest(),b1=b1)
  # Keep the aggregate field executor at 32 workers across profiles.
  for v in [128,256,512]:
   status['profiles'].append(one(v));print('RVV_CLOSED',v,flush=True)
  status.update(rvv_source_VC_Correct=True,assumptions=audit_outputs(rd),rc=3)
 except Exception as e:status['error']=repr(e)
 status['commands']={str(p.relative_to(rd)):json.loads(p.read_text())for p in rd.rglob('*.command.json')}
 (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n');return status
