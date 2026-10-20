"""Persistent-input replay of selected round helpers; not a full kernel certificate."""
from pathlib import Path
import collections,hashlib,json,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[4]
HERE=Path(__file__).resolve().parent
SOURCE=ROOT/'experiments/kernel-wave3/f16-round/round-exact-instance'
PERSISTENT=ROOT/'experiments/kernel-wave3/f16-round/round-latest-case'
TEMP=Path('/tmp/f16-round-native-exact')
MODEL=ROOT/'experiments/kernel-wave3/sqrt/model-native32-direct'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(HERE/n).write_text(json.dumps(v,indent=2)+'\n')
name=sys.argv[1] if len(sys.argv)>1 else 'persistent02'
workspace=HERE/'.build'/name
subprocess.run([sys.executable,str(PERSISTENT/'prepare.py'),str(workspace)],check=True,stdout=subprocess.DEVNULL)
a=workspace/'annotated'
guard=json.loads((workspace/'source-guard.json').read_text())
a_tokens=guard['tokens']
if guard['proof_sha256'] != sha(SOURCE/'proof.patch'):raise RuntimeError('Persistent proof differs from reference')
model_inputs=json.loads((MODEL/'float_model_lock.json').read_text())['files']
inputs={str(p):sha(p) for p in a.iterdir() if p.is_file()}
inputs[str(SOURCE/'proof.patch')]=sha(SOURCE/'proof.patch')
if any(sha(Path(p))!=h for p,h in model_inputs.items()):raise RuntimeError('Model drift before run')
save(name+'-input-snapshot.json',{'proof_sha256':sha(SOURCE/'proof.patch'),'inputs':inputs,'model_lock_sha256':sha(MODEL/'float_model_lock.json'),'tokens':a_tokens,'scope':'Independent direct native32 Bytes. Not original v6 or full vrndne.'})
commands=json.loads((SOURCE/'commands.json').read_text())
results={}
for scope,command in commands.items():
 command=[s.replace(str(TEMP/'annotated'),str(a)).replace(str(TEMP),str(HERE)) for s in command]
 command[command.index('-wp-report-json')+1]=str(HERE/(name+'-'+scope+'-raw.json'))
 if '-wp-session' in command:command[command.index('-wp-session')+1]=str(workspace/(scope+'-session'))
 save(name+'-'+scope+'-command.json',command)
 started=time.monotonic()
 with (HERE/(name+'-'+scope+'.log')).open('w') as log:
  try: code=subprocess.run(command,cwd=a,stdout=log,stderr=subprocess.STDOUT,timeout=180).returncode
  except subprocess.TimeoutExpired:code=124
 rawfile=HERE/(name+'-'+scope+'-raw.json')
 raw=json.loads(rawfile.read_text()) if rawfile.exists() else []
 reference=json.loads((SOURCE/(scope+'-raw.json')).read_text())
 results[scope]={'exit':code,'seconds':round(time.monotonic()-started,3),'passed':sum(bool(r['passed']) for r in raw),'total':len(raw),'same_goal_ids':collections.Counter(r['goal'] for r in raw)==collections.Counter(r['goal'] for r in reference),'pending':[r['goal'] for r in raw if not r['passed']]}
 save(name+'-results.json',results)
results['posthash']={'source_unchanged':all(sha(Path(p))==h for p,h in inputs.items()),'model_unchanged':all(sha(Path(p))==h for p,h in model_inputs.items())}
save(name+'-results.json',results)
print(json.dumps(results,indent=2))
