from environment import repo_root
import pathlib,subprocess,json,shutil
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
def run(rd):
 rd=pathlib.Path(rd).resolve();rd.mkdir(parents=True,exist_ok=True)
 cmd=[str(R/'.local/qcp/env-exec.sh'),'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/strategies/qs8_array.strategies'),'--coq-output-dir='+str(rd),'--coq-logic-path=Qs8Strategy']
 p=subprocess.run(cmd,capture_output=True,timeout=300);(rd/'generate.log').write_bytes(p.stdout+p.stderr)
 if p.returncode:raise RuntimeError((p.stdout+p.stderr).decode(errors='replace')[-2000:])
 shutil.copyfile(P/'proof/strategies/qs8_array_strategy_proof.v',rd/'qs8_array_strategy_proof.v')
 text=(rd/'qs8_array_strategy_proof.v').read_text()
 names=__import__('re').findall(r'Lemma (\w+)\s*:',text)
 (rd/'Audit.v').write_text('From Qs8Strategy Require Import qs8_array_strategy_proof.\n'+'\n'.join('Print Assumptions '+n+'.' for n in names)+'\n')
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[{'command':cmd,'rc':0}]
 for n in ['qs8_array_strategy_goal','qs8_array_strategy_proof','Audit']:
  cmd=['prlimit','--as=34359738368:34359738368','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(rd),'Qs8Strategy',n+'.v']
  p=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=630);(rd/(n+'.log')).write_bytes(p.stdout+p.stderr)
  records.append({'command':cmd,'rc':p.returncode})
  if p.returncode:raise RuntimeError((p.stdout+p.stderr).decode(errors='replace')[-2000:])
 (rd/'status.json').write_text(json.dumps({'records':records,'strategies':len(names)},indent=2));return records
def run_public(rd,coq):
 import re
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve();rd.mkdir(parents=True,exist_ok=True)
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[]
 for lib in ['public','neon_public','cmp_public']:
  out=rd/lib;out.mkdir();source=P/'proof/strategies'/lib
  cmd=[str(R/'.local/qcp/env-exec.sh'),'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(source/(lib+'.strategies')),'--coq-output-dir='+str(out),'--coq-logic-path='+lib]
  p=subprocess.run(cmd,capture_output=True,timeout=300);(out/'generate.log').write_bytes(p.stdout+p.stderr)
  records.append({'command':cmd,'rc':p.returncode})
  if p.returncode:raise RuntimeError((p.stdout+p.stderr).decode(errors='replace')[-2000:])
  proof=lib+'_strategy_proof';shutil.copyfile(source/(proof+'.v'),out/(proof+'.v'))
  names=re.findall(r'Lemma (\w+)\s*:',(out/(proof+'.v')).read_text())
  (out/'Audit.v').write_text('From '+lib+' Require Import '+proof+'.\n'+'\n'.join('Print Assumptions '+n+'.' for n in names)+'\n')
  for name in [lib+'_strategy_goal',proof,'Audit']:
   cmd=['prlimit','--as=17179869184:17179869184','--','timeout','600',str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'Project'),'Qs8Model','-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(out),lib,name+'.v']
   p=subprocess.run(cmd,cwd=out,capture_output=True,timeout=630);(out/(name+'.log')).write_bytes(p.stdout+p.stderr);records.append({'command':cmd,'rc':p.returncode})
   if p.returncode:raise RuntimeError((p.stdout+p.stderr).decode(errors='replace')[-2000:])
 (rd/'status.json').write_text(json.dumps({'records':records,'strategies':58},indent=2));return records
if __name__=='__main__':
 import sys
 run(sys.argv[1])
