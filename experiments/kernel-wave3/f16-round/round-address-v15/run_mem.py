"""Bounded checks of a proof-only range-index instantiation candidate."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import time

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('scope',choices=['stores','rte','globals','controls'])
p.add_argument('name')
a=p.parse_args()
here=Path(__file__).resolve().parent
wave=here.parents[1]
source=here/'.build/prepare01/annotated'
model=wave/'sqrt/model-native32-direct'
out=here/'diagnostics'/a.name
out.mkdir(parents=True,exist_ok=False)
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
pins=dict(json.loads((model/'float_model_lock.json').read_text())['files'])
pins.update({str(x):sha(x) for x in source.iterdir() if x.is_file()})
pins.update({str(x):sha(x) for x in [Path(__file__),here/'proof.patch',here/'inputs.json',here/'prepare.py']})
assert all(sha(x)==h for x,h in pins.items())
guard=json.loads((here/'.build/prepare01/source-guard.json').read_text())
assert guard['passed'] and guard['tokens']==5609 and guard['public_spec_bytes_equal']
command=['python3',str(model/'frama-c.py'),'-machdep','gcc_x86_64',
    '-inline-calls','test_neon,test_rvv','-inline-stmt-contracts',
    '-remove-inlined','test_neon,test_rvv','-wp','-wp-rte',
    '-warn-special-float','none','-wp-model','Bytes',
    '-wp-driver',str(source/'extensions.driver'),'-wp-prover','tip',
    '-wp-timeout','30','-wp-memlimit','1024','-wp-par','64',
    '-wp-auto-depth','12','-wp-debug','1','-wp-msg-key','shell,strategy,tactical',
    '-wp-cache','none','-wp-report-json',str(out/'raw.json'),
    '-wp-out',str(out/'.build'),'-wp-session',str(out/'.session'),'-wp-print']
unit=source/'unit.c'
if a.scope=='stores':
    command+=['-wp-fct','vst1q_f32,vst1_f32,vst1_lane_f32,__riscv_vse32_v_f32m8']
elif a.scope=='rte':
    command+=['-wp-fct','equivalent','-wp-prop','mem_access']
elif a.scope=='globals':
    command[command.index('-wp-prover')+1]='tip,z3,cvc5'
    command+=['-wp-prop','@lemma']
else:
    command[command.index('-wp-prover')+1]='tip,z3,cvc5'
    unit=source/'control.c'
    command+=['-wp-fct','round_control_true,round_control_false,round_control_arbitrary_value']
command+=[str(unit)]
launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp',
    '--bind',str(here),str(here),'--dev','/dev','--proc','/proc',
    '--unshare-net','--chdir',str(source),*command]
(out/'command.json').write_text(json.dumps(launcher,indent=2)+'\n')
(out/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic()
with (out/'stdout.log').open('w') as stream:
    process=subprocess.Popen(launcher,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
    try:code=process.wait(timeout=600)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
rows=json.loads((out/'raw.json').read_text()) if (out/'raw.json').exists() else []
log=(out/'stdout.log').read_text()
errors=[line for line in log.splitlines() if any(word in line for word in ['[Failure]','Permission denied','User Error','Error:'])]
result={'scope':a.scope,'exit':code,'seconds':round(time.monotonic()-start,3),
    'total':len(rows),'passed':sum(bool(x['passed']) for x in rows),
    'pending':[x for x in rows if not x['passed']],
    'unique_goal_ids':len({x['goal'] for x in rows})==len(rows),
    'inputs_unchanged':all(sha(x)==h for x,h in pins.items()),'execution_errors':errors,
    'ordinary_c_tokens':5609,'public_spec_unchanged':True,
    'scope_note':'Four actual float-store bodies; checked sqrt store tactics and tighter loop assigns transported to round. Full kernel remains open.',
    'whole_kernel':False,'admitted':False}
expected=json.loads((here.parent/'round-range-v10/diagnostics/root-full01/raw.json').read_text())
expected_ids={x['goal'] for x in expected if x.get('function')=='equivalent' and 'rte_mem_access' in x['property']}
result['selected_scope_nonempty']=len(rows)>0
result['exact_original_43_RTE_ids']=set(x['goal'] for x in rows)==expected_ids and len(rows)==len(expected_ids)==43
result['all_43_closed']=result['exact_original_43_RTE_ids'] and result['passed']==43 and code==0 and result['inputs_unchanged']
(out/'status.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
