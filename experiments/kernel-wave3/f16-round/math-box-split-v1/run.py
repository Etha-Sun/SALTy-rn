"""Three independent logical leaves, no cross-lemma assumptions, fixed model."""
from pathlib import Path
import concurrent.futures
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
    raise ValueError('Fresh /tmp required')
work.mkdir()
out=HERE/'diagnostics'/sys.argv[2]
out.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
case=json.loads((HERE/'case-lock.json').read_text())['files']
if any(sha(HERE/p)!=h for p,h in case.items()):raise RuntimeError('Frozen case drift')
inputs=dict(json.loads((MODEL/'float_model_lock.json').read_text())['files'])
inputs.update({str(p):sha(p) for p in HERE.iterdir() if p.suffix in {'.c','.h','.py'}})
inputs[str(MODEL/'float_model_lock.json')]=sha(MODEL/'float_model_lock.json')
inputs[str(HERE/'case-lock.json')]=sha(HERE/'case-lock.json')
if any(sha(p)!=h for p,h in inputs.items()):raise RuntimeError('Pinned model drift')
(out/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
scopes=['box-equality','boxed-decode-injective','controls']
def run(scope):
    command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes','-machdep','gcc_x86_64',
             '-warn-special-float','none','-wp','-wp-rte','-wp-prover','tip,z3,cvc5',
             '-wp-timeout','30','-wp-memlimit','1024','-wp-par','32','-wp-cache','none',
             '-wp-msg-key','prover:pp_task','-wp-out',str(work/(scope+'-export')),
             '-wp-report-json',str(work/(scope+'-raw.json')),
             '-wp-session',str(work/(scope+'-session'))]
    if scope=='controls':command+=['-wp-fct','box_positive_control,box_wrong_false,box_wrong_nan_injective']
    else:command+=['-wp-prop','@lemma']
    command+=[str(HERE/(scope+'.c'))]
    launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev','--proc','/proc',
              '--unshare-net','--chdir',str(HERE),*command]
    (out/(scope+'-command.json')).write_text(json.dumps(launcher,indent=2)+'\n')
    start=time.monotonic()
    with (out/(scope+'-stdout.log')).open('w') as log:
        process=subprocess.Popen(launcher,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=120)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
    raw=work/(scope+'-raw.json')
    rows=json.loads(raw.read_text()) if raw.exists() else []
    if raw.exists():shutil.copyfile(raw,out/raw.name)
    export=work/(scope+'-export')
    if export.exists():shutil.copytree(export,out/export.name)
    session=work/(scope+'-session')
    if session.exists():shutil.copytree(session,out/session.name)
    pending=[r for r in rows if not r['passed']]
    log=(out/(scope+'-stdout.log')).read_text()
    errors=[e for e in ['User Error','Why3 Error','Unknown prover','Operation not permitted',
                       '[Failed]','Export Error','export error','IPC error',
                       'cannot create session directory','Connection refused'] if e in log]
    accepted=(code==0 and not errors and len(rows)==1 and not pending)
    if scope=='controls':
        expected={('box_wrong_false','box_wrong_false_ensures'),
                  ('box_wrong_nan_injective','box_wrong_nan_injective_ensures')}
        accepted=(code==0 and not errors and len(rows)>2 and len(pending)==2
                  and {(r.get('function'),r['property'])for r in pending}==expected
                  and all(r['verdict']in{'unknown','timeout'}for r in pending))
    return {'scope':scope,'exit':code,'seconds':round(time.monotonic()-start,3),
            'passed':len(rows)-len(pending),'total':len(rows),'pending':pending,
            'execution_errors':errors,'scope_accepted':accepted}
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results=list(pool.map(run,scopes))
result={'scope':'Two independent transparent datatype leaves plus independent controls',
        'selected_scopes':scopes,
        'results':results,'inputs_unchanged':all(sha(p)==h for p,h in inputs.items()),
        'no_cross_lemma_assumptions':True,'new_axioms':False,'whole_kernel_proved':False,
        'original_kernel_vc_net_closed':0}
result['ADT_leaves_and_controls_accepted']=result['inputs_unchanged'] and all(r['scope_accepted']for r in results)
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
raise SystemExit(0 if result['ADT_leaves_and_controls_accepted'] else 1)
