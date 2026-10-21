"""Four-goal sound context-strengthening diagnostic, with all main debts visible."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time
HERE=Path(__file__).resolve().parent;BASE=HERE.parent/'typed-stride-pilot-v04'
mode,name=sys.argv[1:3];assert mode in ['preview','check'] and re.fullmatch('[A-Za-z0-9_-]+',name)
OUT=HERE/'logs'/name;OUT.mkdir(parents=True,exist_ok=False);SOURCE=HERE/('preview' if mode=='preview' else 'annotated')
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest();load=lambda p:json.loads(Path(p).read_text())
pins=dict(load(BASE/'model-lock.json')['files'])
for run in ['callee01','root02']:
 assert load(BASE/'checks'/run/'result.json')['selected_scope_closed']
 for f in ['result.json','raw.json','command.json','inputs.json']:p=BASE/'checks'/run/f;pins[str(p)]=sha(p)
assert load(BASE/'checks/controls01/result.json')['accepted']
for p in [Path(__file__),HERE/'source-audit.json',BASE/'case/frozen.json',BASE/'case/proof.patch',BASE/'goal-inventory.jsonl',*SOURCE.iterdir()]:
 if p.is_file():pins[str(p.resolve())]=sha(p)
assert all(sha(p)==h for p,h in pins.items())
command=load(BASE/'main-checks/main01/command.json')['command']
def put(flag,val):
 if flag in command:command[command.index(flag)+1]=str(val)
 else:command[-1:-1]=[flag,str(val)]
put('-wp-prover','tip');put('-wp-strategy','LoadValidClear');put('-wp-prop','integration_input_allocation,__riscv_vle32_v_u32m8');put('-wp-report-json',OUT/'raw.json');put('-wp-session',OUT/'session');put('-wp-out',OUT/'wp');command[-1]=str(SOURCE/'unit.c')
expected={json.loads(x)['goal'] for x in (BASE/'goal-inventory.jsonl').read_text().splitlines() if ('_integration_input_allocation_' in json.loads(x)['goal'] or '_test_rvv_call___riscv_vle32_v_u32m8_' in json.loads(x)['goal'])};assert len(expected)==4
(OUT/'command.json').write_text(json.dumps(dict(command=command,cwd=str(SOURCE),budget_seconds=180,expected_goal_ids=sorted(expected)),indent=2)+'\n');(OUT/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');start=time.monotonic();exhausted=False
with (OUT/'run.log').open('w') as log:
 proc=subprocess.Popen(command,cwd=SOURCE,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=proc.wait(timeout=180)
 except subprocess.TimeoutExpired:os.killpg(proc.pid,signal.SIGTERM);proc.wait(timeout=10);code=124;exhausted=True
raw=load(OUT/'raw.json') if (OUT/'raw.json').exists() else [];actual={x['goal'] for x in raw};errors=re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly',(OUT/'run.log').read_text(),re.I)
result=dict(exit=code,seconds=round(time.monotonic()-start,3),mode=mode,budget_seconds=180,budget_exhausted=exhausted,raw=raw,exact_four_goal_ids=actual==expected and len(raw)==4,execution_errors=sorted(set(errors)),inputs_unchanged=all(sha(p)==h for p,h in pins.items()),admitted=False,original_kernel_result=False,complete_main=False,scope='Two input-allocation invariant checks and two real load caller preconditions together. Other main97/raw99 predecessor debts retained, not discharged by this diagnostic.')
result['four_scope_closed']=mode=='check' and code==0 and actual==expected and len(raw)==4 and all(x['passed'] for x in raw) and not errors and result['inputs_unchanged'];(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));raise SystemExit(code)
