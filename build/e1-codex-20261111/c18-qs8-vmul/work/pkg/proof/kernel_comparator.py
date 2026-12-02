from environment import repo_root
"""Regenerate the read-only comparator and check its entire QCP interface."""
import pathlib,subprocess,json,re,time,concurrent.futures
P=pathlib.Path(__file__).resolve().parents[1]
R=repo_root(P)
def run(rd,coq,strategies,jobs=32):
 assert jobs==32
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve();strategies=pathlib.Path(strategies).resolve();rd.mkdir(parents=True);(rd/'Proofs').mkdir();records=[]
 source=(P/'proof/comparator/compare.c').read_text();header=(P/'proof/comparator/compare.h').read_text()
 sig=source[source.index('int compare_bytes'):source.index('\n{')].strip()
 assert sig+';' in header,'comparator caller contract differs from body'
 unit='typedef signed char int8_t;typedef unsigned long long size_t;\n'+(P/'proof/strategies/cmp_public/cmp_public_def.h').read_text()+f'\n/*@ include strategies "{P}/proof/strategies/cmp_public/cmp_public.strategies" */\n'+re.sub(r'^#include.*\n','',source,flags=re.M)
 (rd/'unit.c').write_text(unit)
 cmd=['gcc','-E','-P','-CC','-nostdinc',str(rd/'unit.c'),'-o',str(rd/'flat.c')];q=subprocess.run(cmd,capture_output=True,timeout=60);assert q.returncode==0,q.stderr
 cmd=[str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'flat.c'),'--coq-output-dir='+str(rd),'--coq-logic-path=Qs8Comparator','-slp',str(P/'proof/strategies/cmp_public'),'cmp_public']
 q=subprocess.run(cmd,capture_output=True,timeout=600);(rd/'generation.log').write_bytes(q.stdout+q.stderr);records.append({'command':cmd,'rc':q.returncode});assert q.returncode==0
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 def compile(p):
  cmd=['prlimit','--as=17179869184:17179869184','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'Project'),'Qs8Model','-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(strategies/'cmp_public'),'cmp_public','-Q',str(rd),'Qs8Comparator',str(p)]
  t=time.time();q=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=630);p.with_suffix('.log').write_bytes(q.stdout+q.stderr);return {'command':cmd,'rc':q.returncode,'seconds':time.time()-t}
 rec=compile(rd/'flat_goal.v');records.append(rec);assert rec['rc']==0
 raw=(rd/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (\w+) : (\w+)\.',raw[raw.index('Module Type VC_Correct.'):],re.M);assert len(fields)==9
 for n,g in fields:(rd/'Proofs'/(n+'.v')).write_text((P/'proof/coq/comparator'/(n+'.v')).read_text())
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:records+=list(pool.map(compile,[rd/'Proofs'/(n+'.v') for n,g in fields]))
 assert all(q['rc']==0 for q in records)
 text='From Qs8Comparator Require Import flat_goal.\nFrom cmp_public Require Import cmp_public_strategy_proof.\n'+'\n'.join('From Qs8Comparator.Proofs Require Import '+n+'.' for n,g in fields)+'\nModule CompleteComparator <: VC_Correct.\nInclude cmp_public_strategy_proof.\n'+'\n'.join('Definition '+n+' : '+g+' := '+n+'.'+n+'.' for n,g in fields)+'\nEnd CompleteComparator.\n'
 (rd/'Complete.v').write_text(text);rec=compile(rd/'Complete.v');records.append(rec);assert rec['rc']==0
 result={'jobs':jobs,'required_fields':len(fields),'comparator_proved':True,'partial':False,'rc':0,'records':records};(rd/'status.json').write_text(json.dumps(result,indent=2));return result
if __name__=='__main__':
 import sys
 print(run(*sys.argv[1:4]))
