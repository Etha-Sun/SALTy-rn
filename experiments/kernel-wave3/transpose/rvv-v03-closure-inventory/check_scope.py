"""Bounded exact-snapshot callee bodies/caller preconditions; no candidate mutation."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time
HERE=Path(__file__).resolve().parent;BASE=HERE.parent/'rvv-address-pilot-v03';SOURCE=BASE/'case/.build/prepare01/annotated'
mode,name=sys.argv[1:3]
assert mode in ['callee-bodies','caller-pre'] and re.fullmatch('[A-Za-z0-9_-]+',name)
OUT=HERE/'checks'/name;OUT.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
assert load(BASE/'diagnostics/controls01/result.json')['accepted']
assert all(g['passed'] for g in load(BASE/'diagnostics/root02/raw.json'))
lock=load(BASE/'model-lock.json')['files'];pins=dict(lock)
for p in [Path(__file__),HERE/'goals.jsonl',HERE/'scope-review.json',BASE/'case/frozen.json',BASE/'case/proof.patch',BASE/'case/.build/prepare01/guard.json',BASE/'diagnostics/controls01/raw.json',BASE/'diagnostics/controls01/result.json',BASE/'diagnostics/root02/raw.json',BASE/'diagnostics/root02/inputs.json',BASE/'pointer-review.json',*SOURCE.iterdir()]:
 if p.is_file():pins[str(p.resolve())]=sha(p)
assert all(sha(p)==h for p,h in pins.items())
command=load(BASE/'diagnostics/pointers01/command.json')
# Existing candidate wrapper forces WP64. Use its identical pinned underlying
# Typed frontend directly to honor this bounded WP32 scheduling request.
frontend=Path(lock and next(k for k in lock if k.endswith('/handoff-model-front/float_model_lock.json'))).parent/'frama-c.py'
pins[str(frontend)]=sha(frontend)
command[:1]=['python3',str(frontend)]
command[command.index('-wp-par')+1]='32'
command[command.index('-wp-prover')+1]='tip,cvc5,z3'
command[command.index('-wp-report-json')+1]=str(OUT/'raw.json')
command[command.index('-wp-session')+1]=str(OUT/'session')
i=command.index('-wp-prop');del command[i:i+2]
command.remove('-wp-print')
command[-1]=str(SOURCE/'unit.c')
inventory=[json.loads(s) for s in (HERE/'goals.jsonl').read_text().splitlines()]
if mode=='callee-bodies':
 functions=['__riscv_vsetvl_e32m8','__riscv_vle32_v_u32m8','__riscv_vsse32_v_u32m8','proof_transpose_algebra','proof_transpose_subrange']
 command[command.index('-wp-fct')+1]=','.join(functions)
 selected=[g for g in inventory if not g['goal'].startswith('typed_raw_fma_test_rvv_')]
 budget=300
else:
 command[command.index('-wp-fct')+1]='test_rvv'
 command[-1:-1]=['-wp-prop','@requires']
 selected=[g for g in inventory if g['goal'].startswith('typed_raw_fma_test_rvv_call_')]
 budget=600
expected={g['goal'] for g in selected};structural={g['goal'] for g in selected if g['goal'].endswith(('_terminates','_exits'))}
(OUT/'command.json').write_text(json.dumps({'command':command,'cwd':str(SOURCE),'budget_seconds':budget,'mode':mode},indent=2)+'\n')
(OUT/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n');(OUT/'expected-goals.json').write_text(json.dumps(selected,indent=2)+'\n')
start=time.monotonic();exhausted=False
with (OUT/'run.log').open('w') as log:
 p=subprocess.Popen(command,cwd=SOURCE,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=p.wait(timeout=budget)
 except subprocess.TimeoutExpired:
  os.killpg(p.pid,signal.SIGTERM);p.wait(timeout=10);code=124;exhausted=True
raw=load(OUT/'raw.json') if (OUT/'raw.json').exists() else []
actual={g['goal'] for g in raw};errors=re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly',(OUT/'run.log').read_text(),re.I)
result={'mode':mode,'exit':code,'seconds':round(time.monotonic()-start,3),'budget_seconds':budget,'budget_exhausted':exhausted,'raw_obligations':{'passed':sum(bool(g['passed']) for g in raw),'total':len(raw)},'pending':[g for g in raw if not g['passed']],'generated_table_goal_count':len(expected),'missing_nonstructural_goals':sorted(expected-actual-structural),'structural_terminates_exits_not_in_raw':sorted(structural-actual),'unexpected_goals':sorted(actual-expected),'duplicate_raw_goal_ids':len(actual)!=len(raw),'execution_errors':sorted(set(errors)),'inputs_unchanged':all(sha(p)==h for p,h in pins.items()),'complete':False,'admitted':False,'original_kernel_result':False,'scope':'Selected actual callee full bodies or main caller preconditions only, same frozen RVV C variant. No NEON/full-main proof. Wpo table structural terminates/exits may not be in raw; all loop variants and other obligations must appear.'}
result['selected_scope_closed']=bool(raw) and code==0 and all(g['passed'] for g in raw) and not result['missing_nonstructural_goals'] and not result['unexpected_goals'] and not result['duplicate_raw_goal_ids'] and not errors and result['inputs_unchanged']
(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));raise SystemExit(code)
