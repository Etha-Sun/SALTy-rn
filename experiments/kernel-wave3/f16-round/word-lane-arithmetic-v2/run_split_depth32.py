"""Runner-only diagnostic depth32: TIP positives and actual SMT negatives."""
from pathlib import Path
from collections import Counter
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
if any(sha(HERE/p)!=h for p,h in case.items()):raise RuntimeError('Case drift')
inputs=dict(json.loads((MODEL/'float_model_lock.json').read_text())['files'])
inputs.update({str(HERE/p):h for p,h in case.items()})
for p in [HERE/'case-lock.json',HERE/'split-controls-whitelist.json',Path(__file__).resolve(),
          MODEL/'float_model_lock.json']:
    inputs[str(p)]=sha(p)
if any(sha(p)!=h for p,h in inputs.items()):raise RuntimeError('Pinned input drift')
(out/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
white=json.loads((HERE/'split-controls-whitelist.json').read_text())
key=lambda r:(r['goal'],r['property'],r['function'])
expected_negative={(r['function'],r['property'])for r in white['negative_pending_exact']}

def run(scope):
    target=out/scope
    target.mkdir()
    spec=white['scopes'][scope]
    # Positive leaf strategies explicitly invoke Z3/CVC5; no default SMT
    # retry between each unfold. Negatives retain real default SMT attempts.
    prover='tip' if scope=='positive' else 'z3,cvc5'
    command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes',
             '-machdep','gcc_x86_64','-warn-special-float','none','-wp','-wp-rte',
             '-wp-prover',prover,'-wp-timeout','30','-wp-memlimit','1024',
             '-wp-par','64',*(['-wp-auto-depth','32']if scope=='positive'else[]),'-wp-cache','none','-wp-msg-key','prover:pp_task',
             '-wp-out',str(work/(scope+'-export')),
             '-wp-session',str(work/(scope+'-session')),
             '-wp-report-json',str(work/(scope+'-raw.json')),
             '-wp-fct',','.join(spec['functions']),str(HERE/'case/arithmetic.c')]
    launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev',
              '--proc','/proc','--unshare-net','--chdir',str(HERE/'case'),*command]
    (target/'command.json').write_text(json.dumps(launcher,indent=2)+'\n')
    start=time.monotonic()
    with (target/'stdout.log').open('w')as log:
        process=subprocess.Popen(launcher,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
        try:code=process.wait(timeout=600 if scope=='positive' else 180)
        except subprocess.TimeoutExpired:
            os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
    for suffix in ['raw.json','export','session']:
        src=work/(scope+'-'+suffix)
        if src.is_file():shutil.copyfile(src,target/'raw.json')
        elif src.is_dir():shutil.copytree(src,target/suffix)
    rows=json.loads((target/'raw.json').read_text())if(target/'raw.json').exists()else[]
    pending=[r for r in rows if not r['passed']]
    log=(target/'stdout.log').read_text()
    errors=[s for s in ['User Error','Why3 Error','Unknown prover','Operation not permitted',
                       '[Failed]','Export Error','export error','IPC error',
                       'cannot create session directory','Connection refused']if s in log]
    exact=Counter(map(key,rows))==Counter(map(key,spec['exact_goals']))
    unique=len(rows)==len({r['goal']for r in rows})
    negative_evidence=[]
    failed_session_attempts=[]
    def walk(x):
        if isinstance(x,dict):
            if 'prover'in x and x.get('verdict')=='failed':failed_session_attempts.append(x)
            for v in x.values():walk(v)
        elif isinstance(x,list):
            for v in x:walk(v)
    for f in (target/'session').rglob('*.json')if(target/'session').exists()else[]:
        walk(json.loads(f.read_text()))
    accepted=(code==0 and exact and unique and not errors and not pending)
    if scope=='negative':
        for row in pending:
            attempts=[r for r in row.get('provers',[])if r['prover'].lower()!='qed']
            exports=list((target/'export').rglob(row['property']+'_Why3_*.smt2'))
            negative_evidence.append({'goal':row['goal'],'actual_nonQed_attempts':attempts,
                                      'smt_exports':{str(f.relative_to(target)):sha(f)for f in exports},
                                      'actually_attempted_SMT':bool(attempts and exports)})
        accepted=(code==0 and exact and unique and not errors and len(pending)==3
                  and {(r['function'],r['property'])for r in pending}==expected_negative
                  and all(r['verdict']in{'unknown','timeout'}for r in pending)
                  and all(e['actually_attempted_SMT']for e in negative_evidence)
                  and not failed_session_attempts)
    result={'scope':scope,'prover_profile':prover,'strategy_depth':32 if scope=='positive'else None,'exit':code,
            'seconds':round(time.monotonic()-start,3),'passed':len(rows)-len(pending),
            'total':len(rows),'exact_whitelist_goal_multiset':exact,'unique_goals':unique,
            'pending':pending,'execution_errors':errors,
            'negative_SMT_attempt_evidence':negative_evidence,
            'session_failed_attempts':failed_session_attempts,'scope_accepted':accepted}
    (target/'result.json').write_text(json.dumps(result,indent=2)+'\n')
    return result

with concurrent.futures.ThreadPoolExecutor(max_workers=2)as pool:
    results=list(pool.map(run,['positive','negative']))
unchanged=all(sha(p)==h for p,h in inputs.items())
result={'scope':'runner-only split control diagnostic; no caller body closure',
        'results':results,'inputs_unchanged':unchanged,
        'scope_accepted':unchanged and all(r['scope_accepted']for r in results),
        'source_model_contract_delta':False,'whole_kernel_proved':False,
        'original_kernel_vc_net_closed':0}
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
raise SystemExit(0 if result['scope_accepted']else 1)
