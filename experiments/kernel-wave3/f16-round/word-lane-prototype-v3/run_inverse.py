"""Host-only bounded pure global bridge diagnostic; no candidate changes."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import signal
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
MODEL=HERE.parents[1]/'f16-native32-fabs-v1'
work=Path(sys.argv[1]).resolve()
if not work.is_relative_to(Path('/tmp')) or work.exists():
    raise ValueError('Fresh /tmp directory required')
work.mkdir()
source=HERE/'inverse-only.c'
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
inputs=dict(json.loads((MODEL/'float_model_lock.json').read_text())['files'])
inputs.update({str(p):sha(p) for p in [source,Path(__file__).resolve(),MODEL/'float_model_lock.json']})
if any(sha(p)!=v for p,v in inputs.items()):raise RuntimeError('Model drift')
(work/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
results=[]
for scope in ['globals','controls']:
    command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes','-machdep','gcc_x86_64',
             '-warn-special-float','none','-wp','-wp-rte','-wp-prover','tip,z3,cvc5',
             '-wp-timeout','30','-wp-memlimit','1024','-wp-par','32','-wp-cache','none',
             '-wp-msg-key','prover:pp_task','-wp-out',str(work/(scope+'-export')),
             '-wp-report-json',str(work/(scope+'-raw.json'))]
    if scope=='globals':command+=['-wp-prop','@lemma']
    else:command+=['-wp-fct','inverse_wrong_false,inverse_boundary_control']
    command+=[str(source)]
    launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev','--proc','/proc',
              '--unshare-net','--chdir',str(work),*command]
    (work/(scope+'-command.json')).write_text(json.dumps(launcher,indent=2)+'\n')
    start=time.monotonic()
    with (work/(scope+'-stdout.log')).open('w') as log:
        process=subprocess.Popen(launcher,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=120)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
    raw=work/(scope+'-raw.json')
    rows=json.loads(raw.read_text()) if raw.exists() else []
    pending=[r for r in rows if not r['passed']]
    results.append({'scope':scope,'exit':code,'seconds':round(time.monotonic()-start,3),
                    'passed':len(rows)-len(pending),'total':len(rows),'pending':pending})
result={'scope':'pure global lemma isolation; not original/kernel closure','results':results,
        'inputs_unchanged':all(sha(p)==h for p,h in inputs.items()),'new_axioms':False}
errors=[]
for scope in ['globals','controls']:
    log=(work/(scope+'-stdout.log')).read_text()
    errors.extend([e for e in ['User Error','Why3 Error','Unknown prover','Operation not permitted',
                   '[Failed]','Export Error','export error','IPC error','Connection refused'] if e in log])
glob,ctrl=results
neg=ctrl['pending']
accepted=(result['inputs_unchanged'] and not errors and glob['exit']==0 and glob['total']==2
          and not glob['pending'] and ctrl['exit']==0 and ctrl['total']>1 and len(neg)==1
          and neg[0]['function']=='inverse_wrong_false'
          and neg[0]['property']=='inverse_wrong_false_ensures'
          and neg[0]['verdict'] in {'unknown','timeout'})
result.update({'execution_errors':errors,'pure_bridge_scope_accepted':accepted,
               'whole_kernel_proved':False,'original_kernel_vc_net_closed':0})
(work/'result.json').write_text(json.dumps(result,indent=2)+'\n')
out=HERE/'diagnostics/inverse-isolation01'
out.mkdir(parents=True,exist_ok=False)
for p in work.iterdir():
    if p.is_dir():shutil.copytree(p,out/p.name)
    else:shutil.copyfile(p,out/p.name)
print(json.dumps(result,indent=2))
raise SystemExit(0 if accepted else 1)
