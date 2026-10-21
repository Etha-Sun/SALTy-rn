"""Fresh controls and actual five-callee body check for a marked C/shim variant."""
from pathlib import Path
import hashlib,json,os,re,signal,subprocess,sys,time
HERE=Path(__file__).resolve().parent;SOURCE=HERE/'case/.build/prepare01/annotated'
mode,name=sys.argv[1:3];assert mode in ['controls','bodies','store-core'] and re.fullmatch('[A-Za-z0-9_-]+',name)
OUT=HERE/'checks'/name;OUT.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
manifest=load(HERE/'case/frozen.json');guard=load(HERE/'case/.build/prepare01/guard.json');assert sha(HERE/'case/frozen.json')==guard['frozen_sha256']
pins=dict(load(HERE/'model-lock.json')['files'])
for path in [Path(__file__),HERE/'case/frozen.json',HERE/'case/proof.patch',HERE/'case/.build/prepare01/guard.json',HERE/'model-lock.json',HERE/'goal-inventory.jsonl',HERE/'inventory-result.json',HERE/'review/domain-map.json',HERE/'review/checker-delta.json',*SOURCE.iterdir()]:
 if path.is_file():pins[str(path.resolve())]=sha(path)
assert all(sha(p)==h for p,h in pins.items())
frontend=next(Path(k).parent/'frama-c.py' for k in pins if k.endswith('/handoff-model-front/float_model_lock.json'));pins[str(frontend)]=sha(frontend)
command=['python3',str(frontend),'-wp-why3-config',manifest['wp_why3_config'],'-wp-no-why3-detect','-machdep','gcc_x86_64','-wp','-wp-rte','-wp-par','32','-wp-prover','tip,cvc5,z3','-wp-timeout','30','-wp-memlimit','1024','-wp-auto-depth','64','-wp-cache','none','-wp-model','Typed+raw','-wp-share',manifest['wp_share'],'-wp-report-json',str(OUT/'raw.json'),'-wp-session',str(OUT/'session'),'-wp-out',str(OUT/'wp')]
if mode=='controls':
 unit=OUT/'control.c';unit.write_text('#include '+json.dumps(str(SOURCE/'unit.c'))+'\n/*@ assigns \\nothing; ensures \\true; */\nvoid variant_true(void) {}\n/*@ assigns \\nothing; ensures \\false; */\nvoid variant_false(void) {}\n');pins[str(unit)]=sha(unit)
 command+=['-wp-fct','variant_true,variant_false',str(unit)];budget=180
else:
 command[command.index('-wp-prover')+1]='tip'
 command+=['-wp-debug','1','-wp-msg-key','strategy']
 control=load(HERE/'checks/controls01/result.json');assert control['accepted']
 for p in [HERE/'checks/controls01/result.json',HERE/'checks/controls01/raw.json']:pins[str(p)]=sha(p)
 functions=['__riscv_vsse32_v_u32m8'] if mode=='store-core' else ['__riscv_vsetvl_e32m8','__riscv_vle32_v_u32m8','__riscv_vsse32_v_u32m8','proof_transpose_algebra','proof_transpose_subrange']
 if mode=='store-core':
  command[command.index('-wp-prover')+1]='tip'
  command+=['-wp-prop','@invariant,@assigns']
 command+=['-wp-fct',','.join(functions),str(SOURCE/'unit.c')];budget=300
(OUT/'command.json').write_text(json.dumps({'command':command,'cwd':str(SOURCE),'budget_seconds':budget},indent=2)+'\n');(OUT/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic();exhausted=False
with (OUT/'run.log').open('w') as log:
 p=subprocess.Popen(command,cwd=SOURCE,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
 try:code=p.wait(timeout=budget)
 except subprocess.TimeoutExpired:
  os.killpg(p.pid,signal.SIGTERM);p.wait(timeout=10);code=124;exhausted=True
raw=load(OUT/'raw.json') if (OUT/'raw.json').exists() else []
errors=re.findall(r'Why3 Error|Operation not permitted|Unix\.Unix_error|unbound variable|not yet implemented|Unknown prover|Fatal error|typing error|syntax error|anomaly',(OUT/'run.log').read_text(),re.I)
result={'mode':mode,'exit':code,'seconds':round(time.monotonic()-start,3),'budget_seconds':budget,'budget_exhausted':exhausted,'raw_obligations':{'passed':sum(bool(g['passed']) for g in raw),'total':len(raw)},'pending':[g for g in raw if not g['passed']],'execution_errors':sorted(set(errors)),'inputs_unchanged':all(sha(p)==h for p,h in pins.items()),'complete':False,'admitted':False,'ordinary_C_shim_variant':True,'original_kernel_result':False,'scope':'Fresh variant controls or five actual callee full bodies only. Main caller preconditions/body, NEON and original char/uintptr implementations remain unproved. No prior v03 proof counts inherited.'}
if mode=='controls':
 positive=[g for g in raw if g['function']=='variant_true' and g['property'].endswith('_ensures')];negative=[g for g in raw if g['function']=='variant_false' and g['property'].endswith('_ensures')]
 result['accepted']=code==0 and len(positive)==len(negative)==1 and positive[0]['passed'] and not negative[0]['passed'] and negative[0].get('verdict')!='failed' and not errors and result['inputs_unchanged']
else:
 selected=[g for g in [json.loads(s) for s in (HERE/'goal-inventory.jsonl').read_text().splitlines()] if not g['goal'].startswith('typed_raw_fma_test_rvv_')]
 if mode=='store-core':selected=[g for g in selected if g['goal'].startswith('typed_raw_fma_riscv_vsse32_v_u32m8_') and ('_loop_invariant' in g['goal'] or '_assigns' in g['goal'])]
 expected={g['goal'] for g in selected};actual={g['goal'] for g in raw};structural={g for g in expected if g.endswith(('_terminates','_exits'))}
 result.update(generated_table_goal_count=len(expected),missing_nonstructural_goals=sorted(expected-actual-structural),structural_not_in_raw=sorted(structural-actual),unexpected_goals=sorted(actual-expected),duplicate_raw_goal_ids=len(actual)!=len(raw),functions_with_body_ensures=sorted({g['function'] for g in raw if '_ensures' in g['goal']}))
 if mode=='store-core':
  targets={'typed_raw_fma_riscv_vsse32_v_u32m8_'+x for x in ['loop_invariant_2_preserved','loop_invariant_3_preserved','loop_assigns_part3']}
  hits=[g for g in raw if g['goal'] in targets];result['three_targets']=hits
  result['three_target_scope_closed']=len(hits)==3 and all(g['passed'] for g in hits) and code==0 and not errors and result['inputs_unchanged']
 result['selected_scope_closed']=mode=='bodies' and code==0 and bool(raw) and all(g['passed'] for g in raw) and not result['missing_nonstructural_goals'] and not result['unexpected_goals'] and not result['duplicate_raw_goal_ids'] and result['functions_with_body_ensures']==sorted(functions) and not errors and result['inputs_unchanged']
(OUT/'result.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result));raise SystemExit(code)
