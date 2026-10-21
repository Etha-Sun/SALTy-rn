"""One entry VC's sound context-strengthening diagnostic; never admission."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time
HERE=Path(__file__).resolve().parent
BASE=HERE.parent/'typed-stride-pilot-v02'
mode,name=sys.argv[1:3]
assert mode in ['preview','check'] and re.fullmatch('[A-Za-z0-9_-]+',name)
OUT=HERE/'logs'/name;OUT.mkdir(parents=True,exist_ok=False)
source=HERE/('preview' if mode=='preview' else 'annotated')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
pins=dict(json.loads((BASE/'model-lock.json').read_text())['files'])
for p in [Path(__file__),BASE/'model-lock.json',BASE.parent/'typed-stride-pilot-v01/checks/callee01/command.json',BASE/'preview-match-review.json',*source.iterdir()]:
 if p.is_file():pins[str(p.resolve())]=sha(p)
assert all(sha(p)==h for p,h in pins.items())
command=json.loads((BASE.parent/'typed-stride-pilot-v01/checks/callee01/command.json').read_text())['command']
def replace(flag,value):
 if flag in command:command[command.index(flag)+1]=str(value)
 else:command[-1:-1]=[flag,str(value)]
replace('-wp-prover','tip');replace('-wp-auto-depth',64)
replace('-wp-prop','@invariant');replace('-wp-fct','__riscv_vsse32_v_u32m8');replace('-wp-strategy','StoreValueStart')
replace('-wp-report-json',OUT/'raw.json');replace('-wp-session',OUT/'session')
replace('-wp-out',OUT/'wp');replace('-wp-debug',1);replace('-wp-msg-key','strategy')
command[-1]=str(source/'unit.c')
(OUT/'command.json').write_text(json.dumps({'command':command,'cwd':str(source),'budget_seconds':180},indent=2)+'\n')
(OUT/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic();exhausted=False
with (OUT/'run.log').open('w') as log:
 p=subprocess.Popen(command,cwd=source,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=p.wait(timeout=180)
 except subprocess.TimeoutExpired:
  os.killpg(p.pid,signal.SIGTERM);p.wait(timeout=10);code=124;exhausted=True
raw=json.loads((OUT/'raw.json').read_text()) if (OUT/'raw.json').exists() else []
entry=[g for g in raw if g['goal']=='typed_raw_fma_riscv_vsse32_v_u32m8_loop_invariant_2_preserved']
other=[g for g in raw if g not in entry]
log=(OUT/'run.log').read_text()
errors=re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly',log,re.I)
result={'exit':code,'seconds':round(time.monotonic()-start,3),'budget_seconds':180,'exhausted':exhausted,'mode':mode,'entry':entry,'generated_other_vcs':other,'execution_errors':sorted(set(errors)),'inputs_unchanged':all(sha(p)==h for p,h in pins.items()),'complete':False,'admitted':False,'original_kernel_result':False,'scope':'Only store value preservation invokes SMT, via exact prior-forall instance then sound clear, one complete Wp.array case decomposition, a second decomposition only in its Diff Indices branch, and shift unfolding. All branches required. Collateral invariant goals have no custom solver attempt. No cuts/model/preconditions/C change.'}
(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result))
raise SystemExit(code)
