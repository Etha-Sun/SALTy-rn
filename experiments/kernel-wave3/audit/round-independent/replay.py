"""Independent replay of the selected round helper closure, not a kernel certificate."""
from pathlib import Path
import collections,hashlib,json,shutil,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[4]
HERE=Path(__file__).resolve().parent
SOURCE=ROOT/'experiments/kernel-wave3/f16-round/round-exact-instance'
TEMP=Path('/tmp/f16-round-native-exact')
MODEL=ROOT/'experiments/kernel-wave3/sqrt/model-native32-direct'
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save(n,v):(HERE/n).write_text(json.dumps(v,indent=2)+'\n')
workspace=HERE/'.build/replay01'
shutil.copytree(TEMP/'plain',workspace/'plain')
shutil.copytree(TEMP/'plain',workspace/'annotated')
a=workspace/'annotated'
r=subprocess.run(['patch','--batch','--fuzz=0','-p1','-i',str(SOURCE/'proof.patch')],cwd=a,capture_output=True,text=True)
(HERE/'fresh-apply.log').write_text(r.stdout+r.stderr)
if r.returncode:raise RuntimeError('Patch replay failed')
sys.path.insert(0,str(ROOT/'tools'))
import shim_c_campaign_private as campaign
for p in (workspace/'plain').iterdir():
 if p.suffix in {'.c','.h'}:
  before=p.read_text();after=(a/p.name).read_text()
  (a/p.name).write_text(campaign.core.restore_assert_locations(before,after,'./'+p.name))
  if campaign.guard.raw_c_tokens(before)!=campaign.guard.raw_c_tokens(after):raise RuntimeError('Ordinary tokens changed '+p.name)
p_tokens,_=campaign.guard.clang_tokens(workspace/'plain','clang-14')
a_tokens,_=campaign.guard.clang_tokens(a,'clang-14')
if p_tokens!=a_tokens or (a/'spec.h').read_bytes()!=(workspace/'plain/spec.h').read_bytes():raise RuntimeError('Preprocessed tokens/spec changed')
shutil.copyfile(TEMP/'annotated/control.c',a/'control.c')
model_inputs=json.loads((MODEL/'float_model_lock.json').read_text())['files']
inputs={str(p):sha(p) for p in a.iterdir() if p.is_file()}
inputs[str(SOURCE/'proof.patch')]=sha(SOURCE/'proof.patch')
if any(sha(Path(p))!=h for p,h in model_inputs.items()):raise RuntimeError('Model drift before run')
save('input-snapshot.json',{'proof_sha256':sha(SOURCE/'proof.patch'),'inputs':inputs,'model_lock_sha256':sha(MODEL/'float_model_lock.json'),'tokens':len(a_tokens),'scope':'Independent direct native32 Bytes. Not original v6 or full vrndne.'})
commands=json.loads((SOURCE/'commands.json').read_text())
results={}
for name,command in commands.items():
 command=[s.replace(str(TEMP/'annotated'),str(a)).replace(str(TEMP),str(HERE)) for s in command]
 if '-wp-session' in command:command[command.index('-wp-session')+1]=str(workspace/(name+'-session'))
 save(name+'-command.json',command)
 started=time.monotonic()
 with (HERE/(name+'.log')).open('w') as log:
  try: code=subprocess.run(command,cwd=a,stdout=log,stderr=subprocess.STDOUT,timeout=180).returncode
  except subprocess.TimeoutExpired:code=124
 rawfile=HERE/(name+'-raw.json')
 raw=json.loads(rawfile.read_text()) if rawfile.exists() else []
 reference=json.loads((SOURCE/(name+'-raw.json')).read_text())
 results[name]={'exit':code,'seconds':round(time.monotonic()-started,3),'passed':sum(bool(r['passed']) for r in raw),'total':len(raw),'same_goal_ids':collections.Counter(r['goal'] for r in raw)==collections.Counter(r['goal'] for r in reference),'pending':[r['goal'] for r in raw if not r['passed']]}
 save('results.json',results)
results['posthash']={'source_unchanged':all(sha(Path(p))==h for p,h in inputs.items()),'model_unchanged':all(sha(Path(p))==h for p,h in model_inputs.items())}
save('results.json',results)
print(json.dumps(results,indent=2))
