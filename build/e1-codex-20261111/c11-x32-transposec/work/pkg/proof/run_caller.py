#!/usr/bin/env python3
"""Verify the public sequential caller against the exact checked body contracts."""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(PKG/'proof/lib'),str(PKG/'proof/gen')]
from runtime import toolchain_root
import caller

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--models',type=Path,required=True);ap.add_argument('--neon-unit',type=Path,required=True);ap.add_argument('--rvv-generation',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True)
 a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);(d/'Observation').mkdir()
 m=a.models.resolve();ng=a.neon_unit.resolve();rg=a.rvv_generation.resolve();root=toolchain_root();flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','VektoRvv','ArrayStrategies']:flags+=['-Q',str(m/n),n]
 flags+=['-Q',str(d/'Observation'),'TransposeObservation']
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 status=dict(command=sys.argv,jobs=a.jobs,scope='Public caller relative to exact whole-body contracts',partial=True,proof_complete=False,rc=1,profiles=[])
 allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
 def save():
  f=d/'status.tmp';f.write_text(json.dumps(status,indent=2)+'\n');f.replace(d/'status.json')
 def run(cmd,sub,tag,seconds=600):
  cmd=['prlimit','--as=17179869184','--','timeout','--kill-after=5',str(seconds),*map(str,cmd)];t=time.monotonic();r=subprocess.run(cmd,cwd=sub,env=env,capture_output=True,text=True);out=r.stdout+r.stderr;(sub/(tag+'.log')).write_text(out)
  rec=dict(command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3));assert r.returncode==0,tag+': '+out[-1200:];return rec,out
 def assumptions(log):
  assert 'addr_of_arrow_field_inv' not in log;resolved={}
  for n in set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}:
   found={x for x in allowed if x==n or x.endswith('.'+n)};assert len(found)==1,(n,found);resolved[n]=found.pop()
  return resolved
 try:
  obs=d/'Observation/Observation.v';shutil.copyfile(PKG/'proof/coq/Observation.v',obs)
  rec,out=run([*flags,obs],d,'observation');status['observation']=rec;status['observation_assumptions']=assumptions(out);save()
  def profile(v):
   sub=d/str(v);sub.mkdir();(sub/'Certificate').mkdir();ns='Public'+str(v);record=dict(vlen=v,rc=1,steps=[])
   try:
    source=sub/'caller.c';binding=caller.generate(v,ng,rg/str(v)/'rvv.c',source)
    if v==128:assert source.read_bytes()==(PKG/'spec.c').read_bytes(),'Static public caller differs from canonical generation'
    # Both declarations, including Require/Ensure, are copied exactly from the
    # freshly generated units whose body VC_Correct is required by the gate.
    record['declarations']={k:hashlib.sha256(binding[k].encode()).hexdigest() for k in ['A','B']}
    record['postcondition']=binding['postcondition']
    tokens=lambda t:re.findall(r'\w+|[^\s]',t)
    for k in ['A','B']:
     post=re.search(r'\bEnsure\s+(.*?)\*/',binding[k],re.S).group(1)
     assert tokens(post)==tokens(binding['postcondition']),k+' common postcondition differs'
    record['exact_common_postcondition']=True
    for cmd,tag in [(['gcc','-E','-P','-CC','-nostdinc','-I'+str(PKG),source,'-o',sub/'caller.i'],'cpp'),([root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(sub/'caller.i'),'--coq-output-dir='+str(sub/'goals'),'--coq-logic-path='+ns,'-slp',PKG/'proof/lib','ArrayStrategies'],'qcp'),([sys.executable,PKG/'proof/lib/scan_goal.py',sub/'goals/caller_goal.v'],'b1')]:
     r,_=run(cmd,sub,tag);record['steps'].append(r)
    ff=[*flags,'-Q',str(sub/'goals'),ns,'-Q',str(sub/'Certificate'),'CallerCertificate'+str(v)]
    r,_=run([*ff,sub/'goals/caller_goal.v'],sub,'goal');record['steps'].append(r)
    text=(sub/'goals/caller_goal.v').read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',text);assert fields and all(x==y for x,y in fields)
    src=f'''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel Arith.
From TransposeObservation Require Import Observation.
From ArrayStrategies Require Import arrays_strategy_goal arrays_strategy_proof.
From {ns} Require Import caller_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac caller_finish := intros; subst; csimpl; vc_quot;
 rewrite ?result_length,?result_idempotent in *;entailer!;first[lia|reflexivity].
Module CheckedCaller : caller_goal.VC_Correct.
Include arrays_strategy_proof.CheckedArrays.
'''
    for n,y in fields:
     body=f' unfold {n}. first[solve[left;caller_finish]|solve[right;caller_finish]|solve[caller_finish]].'
     if not n.endswith('_pure') and f'Definition {n}_aux :=' in text:body=f'unfold {n}. intros Hpure. unfold {n}_aux. caller_finish.'
     src+=f'Lemma proof_of_{n} : {n}.\nProof.\n{body}\nQed.\n'
    src+='End CheckedCaller.\nRecord CallerCertificate : Prop := {\n'
    src+=';\n'.join([*[f' strategy{i} : arrays_strategy_goal.arrays_strategy{i}' for i in range(1,5)],*[f' field_{n} : caller_goal.{n}' for n,y in fields]])+'\n}.\n'
    src+='Definition checked_caller : CallerCertificate := {|\n'
    src+=';\n'.join([*[f' strategy{i} := CheckedCaller.arrays_strategy{i}_correctness' for i in range(1,5)],*[f' field_{n} := CheckedCaller.proof_of_{n}' for n,y in fields]])+'\n|}.\nPrint Assumptions checked_caller.\n'
    checked=sub/'Certificate/CheckedCaller.v';checked.write_text(src);r,out=run([*ff,checked],sub,'proof');record['steps'].append(r);record.update(rc=3,fields=len(fields),assumptions=assumptions(out),caller_vc_correct=True)
    record['sha256']={str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in [source,sub/'caller.i',sub/'goals/caller_goal.v',sub/'goals/caller_goal.vo',checked,checked.with_suffix('.vo')]}
   except Exception as e:record['error']=str(e)
   (sub/'status.json').write_text(json.dumps(record,indent=2)+'\n');return record
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:
   for f in as_completed([pool.submit(profile,v) for v in [128,256,512]]):status['profiles'].append(f.result());save()
  if len(status['profiles'])==3 and all(x['rc']==3 for x in status['profiles']):status['rc']=3
 except Exception as e:status['error']=str(e)
 save();print(json.dumps(dict(rc=status['rc'],profiles=[(r['vlen'],r['rc'],r.get('fields'),r.get('error')) for r in status['profiles']],error=status.get('error'))));return status['rc']
if __name__=='__main__':raise SystemExit(main())
