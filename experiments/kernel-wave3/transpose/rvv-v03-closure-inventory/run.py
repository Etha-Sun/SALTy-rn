"""Inventory exact RVV closure without invoking any prover."""
from pathlib import Path
import hashlib,importlib.util,json,os,re,shutil,subprocess,tempfile,time
HERE=Path(__file__).resolve().parent;ROOT=HERE.parents[3];CANDIDATE=HERE.parent/'rvv-address-pilot-v03';SOURCE=CANDIDATE/'case/.build/prepare01/annotated'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
assert not (HERE/'result.json').exists()
lock=json.loads((CANDIDATE/'model-lock.json').read_text())['files']
pins=dict(lock)
for p in [Path(__file__),HERE/'inventory.ml',ROOT/'tools/shim_c_call_closure.py',CANDIDATE/'model-lock.json',*SOURCE.iterdir()]:
 if p.is_file():pins[str(p.resolve())]=sha(p)
assert all(sha(p)==v for p,v in pins.items())
spec=importlib.util.spec_from_file_location('closure',ROOT/'tools/shim_c_call_closure.py');closure=importlib.util.module_from_spec(spec);spec.loader.exec_module(closure)
with tempfile.TemporaryDirectory(prefix='rvv-proof-closure-') as name:
 dest=Path(name);activated={}
 for p in SOURCE.iterdir():
  if p.suffix not in {'.c','.h'}:continue
  text=p.read_text()
  text=re.sub(r'/\*@\s*ghost\b(.*?)\*/',lambda m:re.sub(r'/@.*?@/','',m[1],flags=re.S),text,flags=re.S)
  text=re.sub(r'//@\s*ghost\b([^\n]*)',r'\1',text)
  (dest/p.name).write_text(text);activated[p.name]=sha(dest/p.name)
 graph=closure._closure(dest/'unit.c',('test_rvv',));graph['ghost_activation_hashes']=activated
(HERE/'call-closure.json').write_text(json.dumps(graph,indent=2)+'\n')
functions=graph['functions'];assert functions==sorted(['test_rvv','proof_transpose_algebra','proof_transpose_subrange','__riscv_vsetvl_e32m8','__riscv_vle32_v_u32m8','__riscv_vsse32_v_u32m8'])
recovered=ROOT.parent/'shim-c/experiments/shim-c-v2/environment-recovery-local/.build';opam=recovered/'opam/shim-local';install=recovered/'install';build=HERE/'.build';build.mkdir(exist_ok=True)
env=dict(os.environ,PATH=str(opam/'bin')+':'+os.environ['PATH'],OCAMLPATH=str(install/'lib')+':'+str(opam/'lib'))
command=[str(opam/'bin/ocamlfind'),'ocamlopt','-thread','-shared','-package','frama-c-wp.core','-open','Frama_c_kernel','-o',str(build/'inventory.cmxs'),str(HERE/'inventory.ml')]
c=subprocess.run(command,env=env,capture_output=True,text=True,timeout=60)
(HERE/'compile.json').write_text(json.dumps({'command':command,'exit':c.returncode,'stdout':c.stdout,'stderr':c.stderr},indent=2)+'\n');assert c.returncode==0
pins[str((build/'inventory.cmxs').resolve())]=sha(build/'inventory.cmxs')
command=json.loads((CANDIDATE/'diagnostics/pointers01/command.json').read_text())
def remove(flag):
 if flag in command:
  i=command.index(flag);del command[i:i+2]
remove('-wp-prop');command.remove('-wp-print')
for flag,value in [('-wp-fct',','.join(functions)),('-wp-prover','none'),('-wp-session',str(build/'session')),('-wp-report-json',str(HERE/'unused-raw.json'))]:command[command.index(flag)+1]=value
command[-1]=str(SOURCE/'unit.c');command[1:1]=['-load-module',str(build/'inventory.cmxs')]
env['WP_INVENTORY_OUT']=str(HERE/'goals.jsonl')
(HERE/'command.json').write_text(json.dumps({'command':command,'cwd':str(SOURCE),'budget_seconds':120,'prover':'none'},indent=2)+'\n');(HERE/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic()
with (HERE/'run.log').open('w') as log:r=subprocess.run(command,cwd=SOURCE,env=env,stdout=log,stderr=subprocess.STDOUT,timeout=120)
goals=[json.loads(x) for x in (HERE/'goals.jsonl').read_text().splitlines()]
previous=json.loads((CANDIDATE/'diagnostics/pointers01/raw.json').read_text());oldids={g['goal'] for g in previous}
assert len({g['goal'] for g in goals})==len(goals) and oldids <= {g['goal'] for g in goals}
result={'exit':r.returncode,'seconds':round(time.monotonic()-start,3),'functions':functions,'external_models':graph['external_models'],'generated_goals':len(goals),'reusable_same_snapshot_pointer_goals':sorted(oldids),'remaining_goal_count':len(goals)-len(oldids),'inputs_unchanged':all(sha(p)==v for p,v in pins.items()),'complete':False,'admitted':False,'scope':'Actual C direct-call closure with ghost functions active for inventory; actual WP none-prover generation only. No body/property is proved by this inventory and no dependency assumed closed.'}
assert r.returncode==0 and result['inputs_unchanged']
(HERE/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
