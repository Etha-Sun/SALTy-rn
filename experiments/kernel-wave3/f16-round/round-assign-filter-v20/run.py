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
p.add_argument('scope',choices=['assigns','magic','helper','caller','globals','controls'])
p.add_argument('name')
p.add_argument('--build',default='root-full01')
a=p.parse_args()
here=Path(__file__).resolve().parent
wave=here.parents[1]
source=here/'.build'/a.build/'annotated'
model=wave/'sqrt/model-native32-direct'
out=here/'diagnostics'/a.name
out.mkdir(parents=True,exist_ok=False)
sha=lambda x:hashlib.sha256(Path(x).read_bytes()).hexdigest()
pins=dict(json.loads((model/'float_model_lock.json').read_text())['files'])
pins.update({str(x):sha(x) for x in source.iterdir() if x.is_file()})
pins.update({str(x):sha(x) for x in [Path(__file__),here/'proof.patch',here/'inputs.json',here/'prepare.py']})
assert all(sha(x)==h for x,h in pins.items())
guard=json.loads((here/'.build'/a.build/'source-guard.json').read_text())
assert guard['passed'] and guard['tokens']==5609 and guard['public_spec_bytes_equal']
command=['python3',str(model/'frama-c.py'),'-machdep','gcc_x86_64',
    '-inline-calls','test_neon,test_rvv','-inline-stmt-contracts',
    '-remove-inlined','test_neon,test_rvv','-wp','-wp-rte',
    '-warn-special-float','none','-wp-model','Bytes',
    '-wp-driver',str(source/'extensions.driver'),'-wp-prover','tip',
    '-wp-timeout','30','-wp-memlimit','1024','-wp-par','64',
    '-wp-auto-depth','128','-wp-debug','1','-wp-msg-key','shell,strategy,tactical',
    '-wp-cache','none','-wp-report-json',str(out/'raw.json'),
    '-wp-out',str(out/'.build'),'-wp-session',str(out/'.session')]
unit=source/'unit.c'
if a.scope=='assigns':
    command+=['-wp-fct','equivalent','-wp-prop','@assigns','-wp-strategy','RoundMagicSMT']
elif a.scope=='magic':
    command[command.index('-wp-prover')+1]='tip'
    command+=['-wp-fct','proof_repr_reencode,proof_magic_abs']
elif a.scope=='helper':
    command+=['-wp-fct','proof_round_read_at']
elif a.scope=='caller':
    command+=['-wp-fct','equivalent','-wp-prop','round_read_span,round_read_index,mem_access']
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
    'scope_note':'One actual private validity helper body and its two real caller interfaces; ordinary C/public spec unchanged. Whole 80-function kernel still open.',
    'whole_kernel':False,'admitted':False}
(out/'status.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
