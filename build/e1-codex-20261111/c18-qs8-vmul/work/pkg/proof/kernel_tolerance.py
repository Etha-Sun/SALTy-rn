from environment import repo_root
"""Regenerate and close the functional observer at all three VLEN values."""
import pathlib,subprocess,json,re,time,concurrent.futures
P=pathlib.Path(__file__).resolve().parents[1]
R=repo_root(P)
def one(rd,coq,strategies,vlen,jobs=32):
 assert jobs==32
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve();strategies=pathlib.Path(strategies).resolve();rd.mkdir(parents=True);(rd/'Proofs').mkdir();records=[]
 import sys
 cmd=[sys.executable,str(P/'proof/observe_generate.py'),'--tolerance','--vlen',str(vlen),'--run-dir',str(rd/'generated')]
 q=subprocess.run(cmd,capture_output=True,timeout=650);(rd/'generation.log').write_bytes(q.stdout+q.stderr);records.append({'command':cmd,'rc':q.returncode});assert q.returncode==3
 generation=json.loads((rd/'generated/status.json').read_text());assert generation['qcp_rc']==0
 (rd/'flat_goal.v').write_text((rd/'generated/qcp/flat_goal.v').read_text())
 unit=(rd/'generated/unit.c').read_text();original=(P/'spec-tolerance.c').read_text()
 from contract_check import declaration,toks
 for side in ['neon','rvv']:
  sig,target=declaration((P/'proof/bridge/bridge.h').read_text(),'test_'+side)
  actual_sig,actual=declaration(unit,'test_'+side)
  assert actual==target.replace('C18_VLMAX',str(vlen//4)) and toks(actual_sig)==toks(sig)
 assert toks(unit[unit.index('int equivalent_observe('):])==toks(original[original.index('int equivalent_observe('):])
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 def compile(p):
  cmd=['prlimit','--as=17179869184:17179869184','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'Project'),'Qs8Model','-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(strategies/'cmp_public'),'cmp_public','-Q',str(rd),'Qs8Observe',str(p)]
  t=time.time();q=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=630);p.with_suffix('.log').write_bytes(q.stdout+q.stderr);return {'command':cmd,'rc':q.returncode,'seconds':time.time()-t}
 rec=compile(rd/'flat_goal.v');records.append(rec);assert rec['rc']==0
 raw=(rd/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (\w+) : (\w+)\.',raw[raw.index('Module Type VC_Correct.'):],re.M);assert len(fields)==8
 for n,g in fields:(rd/'Proofs'/(n+'.v')).write_text((P/'proof/coq/tolerance'/(n+'.v')).read_text())
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:records+=list(pool.map(compile,[rd/'Proofs'/(n+'.v') for n,g in fields]))
 assert all(q['rc']==0 for q in records[1:])
 text='From Qs8Observe Require Import flat_goal.\nFrom cmp_public Require Import cmp_public_strategy_proof.\n'+'\n'.join('From Qs8Observe.Proofs Require Import '+n+'.' for n,g in fields)+'\nModule CompleteToleranceObserver <: VC_Correct.\nInclude cmp_public_strategy_proof.\n'+'\n'.join('Definition '+n+' : '+g+' := '+n+'.'+n+'.' for n,g in fields)+'\nEnd CompleteToleranceObserver.\n'
 (rd/'Complete.v').write_text(text);rec=compile(rd/'Complete.v');records.append(rec);assert rec['rc']==0
 result={'jobs':jobs,'required_fields':len(fields),'tolerance_observer_proved':True,'vlen':vlen,'partial':False,'rc':0,'records':records};(rd/'status.json').write_text(json.dumps(result,indent=2));return result
def run(rd,coq,strategies,jobs=32):
 rd=pathlib.Path(rd).resolve();rd.mkdir(parents=True)
 results=[one(rd/str(v),coq,strategies,v,jobs) for v in (128,256,512)]
 result={'jobs':jobs,'tolerance_observer_proved':True,'required_fields':24,'partial':False,'rc':0,'profiles':results}
 (rd/'status.json').write_text(json.dumps(result,indent=2));return result
if __name__=='__main__':
 import sys
 print(run(*sys.argv[1:4]))
