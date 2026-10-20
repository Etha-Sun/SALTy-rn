"""Bounded selected scope for a sound hypothesis-clearing strategy."""
from pathlib import Path
import argparse
import hashlib
import json
import os
import signal
import subprocess
import time

p = argparse.ArgumentParser()
p.add_argument('scope',choices=['entry','controls'])
p.add_argument('name')
a = p.parse_args()
here = Path(__file__).resolve().parent
case = here/'clear-v01'
source = case/'.build/prepare01/annotated'
out = case/'diagnostics'/a.name
out.mkdir(parents=True,exist_ok=False)
sha = lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
lock = here/'model-lock.json'
pins = dict(json.loads(lock.read_text())['files'])
model_count = len(pins)
pins.update({str(path):sha(path) for path in source.iterdir() if path.is_file()})
pins.update({str(path):sha(path) for path in [Path(__file__),case/'proof.patch',case/'frozen.json',lock]})
assert all(sha(path)==digest for path,digest in pins.items())
command = json.loads((here/'entry02-debug/command.json').read_text())
for flag,value in {'-wp-par':'16','-wp-memlimit':'4096','-wp-prover':'tip',
                   '-wp-auto-depth':'64','-wp-report-json':str(out/'raw.json'),
                   '-wp-out':str(case/'.build'/a.name),'-wp-session':str(case/'.build'/(a.name+'-session')),
                   '-wp-driver':str(source/'complex_fp.driver')}.items():
    command[command.index(flag)+1]=value
command[command.index('-wp-timeout')-1] = str(source/'unit.c')
if a.scope=='controls':
    unit = out/'control.c'
    unit.write_text('#include "'+str(source/'unit.c')+'"\n'
                   '/*@ assigns \\nothing; ensures \\true; */\nvoid entry_control_true(void) {}\n'
                   '/*@ assigns \\nothing; ensures \\false; */\nvoid entry_control_false(void) {}\n')
    command[command.index('-wp-timeout')-1] = str(unit)
    command[command.index('-wp-prover')+1]='z3,cvc5'
    command[command.index('-wp-fct')+1]='entry_control_true,entry_control_false'
    position=command.index('-wp-prop')
    del command[position:position+2]
    pins[str(unit)]=sha(unit)
(out/'command.json').write_text(json.dumps(command,indent=2)+'\n')
(out/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic()
with (out/'stdout.log').open('w') as stream:
    child=subprocess.Popen(command,cwd=source,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
    try: code=child.wait(timeout=360)
    except subprocess.TimeoutExpired:
        os.killpg(child.pid,signal.SIGKILL);child.wait();code=124
rows=json.loads((out/'raw.json').read_text()) if (out/'raw.json').exists() else []
record={'scope':a.scope,'exit':code,'seconds':time.monotonic()-start,
        'passed':sum(bool(r['passed']) for r in rows),'total':len(rows),
        'pending':[r for r in rows if not r['passed']],
        'inputs_unchanged':all(sha(path)==digest for path,digest in pins.items()),
        'model_files':model_count,'complete':False,'admitted':False}
(out/'status.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
