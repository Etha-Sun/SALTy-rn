"""Inspect one original full-run property at a larger finite memory budget."""
from pathlib import Path
import hashlib
import json
import os
import signal
import subprocess
import time

here=Path(__file__).resolve().parent
baseline=here/'diagnostics/root-round-closure01'
out=here/'diagnostics/output-range-memory01'
out.mkdir(exist_ok=False)
meta=json.loads((baseline/'command.json').read_text())
command=meta['command'][:]
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
model=here.parents[1]/'sqrt/model-native32-direct/float_model_lock.json'
pins=dict(json.loads(model.read_text())['files'])
source=here/'.build/root-round-closure01/annotated'
pins.update({str(source/name):digest for name,digest in meta['source_hashes'].items()})
pins[str(Path(__file__))]=sha(__file__)
assert all(sha(path)==digest for path,digest in pins.items())
for flag,value in {'-wp-fct':'equivalent','-wp-prover':'z3,cvc5',
                   '-wp-par':'8','-wp-memlimit':'4096',
                   '-wp-report-json':str(out/'raw.json'),
                   '-wp-out':str(out/'.build'),'-wp-session':str(out/'.session')}.items():
    command[command.index(flag)+1]=value
command+=['-wp-prop','proof_output_range_requires_5','-wp-debug','1','-wp-print']
(out/'command.json').write_text(json.dumps(command,indent=2)+'\n')
(out/'inputs.json').write_text(json.dumps(pins,indent=2)+'\n')
start=time.monotonic()
with (out/'stdout.log').open('w') as stream:
    child=subprocess.Popen(command,stdout=stream,stderr=subprocess.STDOUT,start_new_session=True)
    try:code=child.wait(timeout=300)
    except subprocess.TimeoutExpired:
        os.killpg(child.pid,signal.SIGKILL);child.wait();code=124
rows=json.loads((out/'raw.json').read_text()) if (out/'raw.json').exists() else []
old={r['goal']:r for r in json.loads((baseline/'raw.json').read_text())}
result={'exit':code,'seconds':time.monotonic()-start,
        'passed':sum(bool(r['passed']) for r in rows),'total':len(rows),
        'goal_ids_are_original':all(r['goal'] in old for r in rows),
        'original_results':{r['goal']:old[r['goal']]['verdict'] for r in rows if r['goal'] in old},
        'pending':[r for r in rows if not r['passed']],
        'inputs_unchanged':all(sha(path)==digest for path,digest in pins.items()),
        'model_files':3418,'memory_limit_MiB':4096,
        'scope':'Diagnostic original memory precondition; not full kernel acceptance.',
        'admitted':False}
(out/'status.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result))
