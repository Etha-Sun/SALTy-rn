"""Whole RVV main check on the unchanged frozen typed-stride C/shim variant."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time
HERE=Path(__file__).resolve().parent;SOURCE=HERE/'case/.build/prepare01/annotated'
name=sys.argv[1];assert re.fullmatch('[A-Za-z0-9_-]+',name)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
table=[json.loads(s) for s in (HERE/'goal-inventory.jsonl').read_text().splitlines()]
callee={x['goal'] for x in table if not x['goal'].startswith('typed_raw_fma_test_rvv_') and not x['goal'].endswith(('_terminates','_exits'))}
expected={x['goal'] for x in table if x['goal'].startswith('typed_raw_fma_test_rvv_')}
structural={g for g in expected if g.endswith(('_terminates','_exits'))}
assert len(callee)==36 and len(expected)==99 and len(structural)==2
pins=dict(load(HERE/'model-lock.json')['files'])
for run in ['callee01','root02']:
 folder=HERE/'checks'/run;r=load(folder/'result.json');raw=load(folder/'raw.json');before=load(folder/'inputs.json')
 assert r['selected_scope_closed'] and r['exit']==0 and not r['execution_errors'] and r['inputs_unchanged']
 assert len(raw)==len(callee)==len({x['goal'] for x in raw}) and {x['goal'] for x in raw}==callee and all(x['passed'] for x in raw)
 assert all(sha(p)==h for p,h in before.items())
 for f in ['result.json','raw.json','inputs.json','command.json']:pins[str(folder/f)]=sha(folder/f)
control=load(HERE/'checks/controls01/result.json');assert control['accepted']
manifest=load(HERE/'case/frozen.json');guard=load(HERE/'case/.build/prepare01/guard.json');assert sha(HERE/'case/frozen.json')==guard['frozen_sha256']
for p in [Path(__file__),HERE/'case/frozen.json',HERE/'case/proof.patch',HERE/'case/.build/prepare01/guard.json',HERE/'model-lock.json',HERE/'goal-inventory.jsonl',HERE/'inventory-result.json',HERE/'packaging-audit.json',HERE/'checks/controls01/result.json',HERE/'checks/controls01/raw.json',*SOURCE.iterdir()]:
 if p.is_file():pins[str(p.resolve())]=sha(p)
assert all(sha(p)==h for p,h in pins.items())
OUT=HERE/'main-checks'/name;OUT.mkdir(parents=True,exist_ok=False)
command=load(HERE/'checks/callee01/command.json')['command']
def put(flag,value):
 if flag in command:command[command.index(flag)+1]=str(value)
 else:command[-1:-1]=[flag,str(value)]
put('-wp-fct','test_rvv');put('-wp-prover','tip');put('-wp-strategy','RteLeaf');put('-wp-report-json',OUT/'raw.json');put('-wp-out',OUT/'wp');put('-wp-session',OUT/'session')
assert '-wp-prop' not in command
command[-1]=str(SOURCE/'unit.c');budget=300
(OUT/'command.json').write_text(json.dumps(dict(command=command,cwd=str(SOURCE),budget_seconds=budget,scope='Entire RVV main99 table/97 expected raw, all callpre/assert/invariant/RTE/assigns/termination/postconditions retained; source hints precede CLI last fallback.'),indent=2)+'\n')
(OUT/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');start=time.monotonic();exhausted=False
with (OUT/'run.log').open('w') as log:
 proc=subprocess.Popen(command,cwd=SOURCE,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=proc.wait(timeout=budget)
 except subprocess.TimeoutExpired:
  os.killpg(proc.pid,signal.SIGTERM);proc.wait(timeout=10);code=124;exhausted=True
raw=load(OUT/'raw.json') if (OUT/'raw.json').exists() else [];actual={x['goal'] for x in raw};log=(OUT/'run.log').read_text();errors=re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly',log,re.I)
missing=sorted(expected-actual-structural);unexpected=sorted(actual-expected);unchanged=all(sha(p)==h for p,h in pins.items())
calls={g for g in expected if '_call_' in g};assert len(calls)==11
result=dict(exit=code,seconds=round(time.monotonic()-start,3),budget_seconds=budget,budget_exhausted=exhausted,raw_obligations=dict(passed=sum(bool(x['passed']) for x in raw),total=len(raw)),pending=[x for x in raw if not x['passed']],missing_nonstructural_goals=missing,structural_not_in_raw=sorted(structural-actual),unexpected_goals=unexpected,duplicate_raw_goal_ids=len(raw)!=len(actual),call_pre_goal_ids=sorted(calls),call_pre_raw_records=[x for x in raw if x['goal'] in calls],execution_errors=sorted(set(errors)),inputs_unchanged=unchanged,admitted=False,original_kernel_result=False,ordinary_C_shim_variant=True,complete=False,scope='Entire test_rvv main only, same frozen normalized RVV/typed-stride shim variant; exact five bodies already checked twice. NEON/original uintptr/char-path equivalence remains unproved.')
result['main_scope_closed']=code==0 and len(raw)==97 and actual==expected-structural and all(x['passed'] for x in raw) and not errors and unchanged
(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));raise SystemExit(code)
