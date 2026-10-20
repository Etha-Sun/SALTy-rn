"""Fresh finite replay of the previously admitted Typed f32-vadd snapshot."""
from pathlib import Path
from collections import Counter
import hashlib,json,shutil,subprocess,time
ROOT=Path(__file__).resolve().parents[3]
HERE=Path(__file__).resolve().parent
OLD=ROOT.parent/'shim-c'
SOURCE=OLD/'experiments/shim-c-v2/handoff-replay/f32-vadd'
MODEL=OLD/'experiments/shim-c-v2/handoff-model-front'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(name,value): (HERE/name).write_text(json.dumps(value,indent=2)+'\n')
def run(command,name,budget,cwd):
 save(name+'-command.json',command)
 with (HERE/(name+'.log')).open('w') as log:
  started=time.monotonic()
  try: code=subprocess.run(command,cwd=cwd,stdout=log,stderr=subprocess.STDOUT,timeout=budget).returncode
  except subprocess.TimeoutExpired: code=124
 return {'exit':code,'seconds':round(time.monotonic()-started,3)}
def main():
 old=json.loads((SOURCE/'logs/local-smoke-01-summary.json').read_text())
 workspace=HERE/'.build/smoke01'
 if workspace.exists(): raise RuntimeError('Fresh run required')
 shutil.copytree(SOURCE/'.build/local-smoke-01/plain',workspace/'plain')
 shutil.copytree(SOURCE/'.build/local-smoke-01/annotated',workspace/'annotated')
 annotated=workspace/'annotated'
 generated=old['source_guard']['generated']
 if any(sha(annotated/k)!=v for k,v in generated.items()):raise RuntimeError('Archived annotated snapshot drifted')
 lock=json.loads((MODEL/'float_model_lock.json').read_text())
 inputs={str(OLD/k if not Path(k).is_absolute() else Path(k)):v for k,v in lock['files'].items()}
 mismatches=[p for p,v in inputs.items() if sha(Path(p))!=v]
 if mismatches:raise RuntimeError('Pinned environment drift: '+repr(mismatches[:5]))
 save('smoke01-inputs.json',{'source_commit':'1b5c46253105caee4f22dd003f1b6e49bd955978','archived_snapshot':str(SOURCE),'annotated':generated,'model_inputs':inputs,'old_sourceguard':old['source_guard'],'scope':'Fresh diagnostic full replay; old and installed Typed model preserved. Not a new kernel admission.'})
 command=list(old['actual_command'])
 for flag in ['-wp-why3-config']:
  i=command.index(flag);value=command[i+1];del command[i:i+2];command[1:1]=[flag,value]
 command[command.index('-wp-par')+1]='24'
 command[command.index('-wp-report-json')+1]=str(HERE/'smoke01.json')
 command=[x.replace(str(SOURCE/'.build/local-smoke-01/annotated'),str(annotated)) for x in command]
 control=annotated/'wave3-control.c'
 control.write_text('#include "unit.c"\n/*@ assigns \\nothing; ensures \\true; */\nvoid wave3_true(void) {}\n/*@ assigns \\nothing; ensures \\false; */\nvoid wave3_false(void) {}\n')
 control_command=list(command)
 control_command[control_command.index(str(annotated/'unit.c'))]=str(control)
 control_command[control_command.index('-wp-report-json')+1]=str(HERE/'control01.json')
 control_command+=['-wp-fct','wave3_true,wave3_false']
 status=run(control_command,'control01',180,annotated)
 raw=json.loads((HERE/'control01.json').read_text()) if (HERE/'control01.json').exists() else []
 true=[x for x in raw if x.get('function')=='wave3_true' and x['property'].endswith('ensures')]
 false=[x for x in raw if x.get('function')=='wave3_false' and x['property'].endswith('ensures')]
 status['accepted']=status['exit']==0 and len(true)==len(false)==1 and true[0]['passed'] and not false[0]['passed']
 save('control01-summary.json',status)
 if not status['accepted']:return
 result=run(command,'smoke01',900,annotated)
 raw=json.loads((HERE/'smoke01.json').read_text()) if (HERE/'smoke01.json').exists() else []
 previous=json.loads((SOURCE/'logs/local-smoke-01.json').read_text())
 result.update(total=len(raw),passed=sum(x['passed'] for x in raw),goal_ids_match=Counter(x['goal'] for x in raw)==Counter(x['goal'] for x in previous),source_unchanged=all(sha(annotated/k)==v for k,v in generated.items()),model_unchanged=all(sha(Path(p))==v for p,v in inputs.items()),scope='Full old f32-vadd Typed snapshot smoke, no new kernel proof; controls are not consistency theorem.')
 save('smoke01-summary.json',result)
 print(json.dumps(result),flush=True)
if __name__=='__main__':main()
