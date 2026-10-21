"""Read actual complete body evidence; never turn partial runs into complete proof."""
from pathlib import Path
import collections,hashlib,json,shutil,sys
HERE=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
load=lambda p:json.loads(Path(p).read_text())
names=sys.argv[1:];assert names and len(set(names))==len(names)
table=[json.loads(s) for s in (HERE/'goal-inventory.jsonl').read_text().splitlines()]
expected={x['goal'] for x in table if not x['goal'].startswith('typed_raw_fma_test_rvv_') and not x['goal'].endswith(('_terminates','_exits'))}
assert len(expected)==36
out=HERE/'evidence'/('body-'+"-".join(names));out.mkdir(parents=True,exist_ok=False)
reports=[]
for name in names:
 run=HERE/'checks'/name;result=load(run/'result.json');raw=load(run/'raw.json');pins=load(run/'inputs.json');ids=[x['goal'] for x in raw]
 rows=[]
 for f in [run/'result.json',run/'raw.json',run/'command.json',run/'inputs.json',run/'run.log',*list((run/'session/script').glob('*.json'))]:
  dest=out/name/f.name;dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dest);assert sha(f)==sha(dest);rows.append(dict(source=str(f),copy=str(dest),sha256=sha(dest)))
 trees=[]
 for f in (run/'session/script').glob('*.json'):
  tactics=[];leaves=[]
  def walk(xs,path=()):
   if not xs:leaves.append(dict(path=list(path),records=[]));return
   valid=[x for x in xs if 'prover' in x and x.get('verdict')=='valid']
   if valid:
    leaves.append(dict(path=list(path),records=valid,unused_alternatives=len(xs)-len(valid)));return
   for x in xs:
    if 'tactic' in x:
     tactics.append(x['tactic'])
     for label,children in x['children'].items():walk(children,path+(label,))
    else:leaves.append(dict(path=list(path),records=[x]))
  walk(load(f));trees.append(dict(script=f.name,sha256=sha(f),tactics=len(tactics),tactic_counts=dict(collections.Counter(tactics)),leaves=leaves,all_recorded_leaves_valid=all(x['records'] and all(r.get('verdict')=='valid' for r in x['records']) for x in leaves)))
 command=load(run/'command.json')['command'];pins_ok=all(sha(p)==h for p,h in pins.items())
 checks=dict(exit_zero=result['exit']==0,exact36=len(raw)==len(expected)==len(set(ids)) and set(ids)==expected,all_raw_valid=all(x['passed'] and x['verdict']=='valid' for x in raw),selected_scope_closed=result['selected_scope_closed'],execution_errors_empty=not result['execution_errors'],run_report_inputs_unchanged=result['inputs_unchanged'],current_all_before_pins_match=pins_ok,global_tip=command[command.index('-wp-prover')+1]=='tip',all_actual_script_leaves_valid=all(x['all_recorded_leaves_valid'] for x in trees))
 reports.append(dict(run=name,seconds=result['seconds'],checks=checks,checked_before_pins=len(pins),persistent_files=rows,actual_script_trees=trees,scope_closed=all(checks.values())))
report=dict(scope='Same frozen marked C/shim variant, complete five-callee36 obligations only. No original-kernel or main/NEON result.',expected_goal_ids=sorted(expected),candidate_construction=load(HERE/'construction.json'),runs=reports,all_runs_closed=all(x['scope_closed'] for x in reports),independent_repeat_checked=len(reports)>1,admitted=False,original_kernel_result=False)
(out/'review.json').write_text(json.dumps(report,indent=2)+'\n');print(json.dumps(dict(out=str(out/'review.json'),all_runs_closed=report['all_runs_closed'],runs=[dict(name=x['run'],seconds=x['seconds'],checks=x['checks']) for x in reports])))
