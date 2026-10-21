"""Fresh source-copy replay of complete vector13/scalar/ghost body closure."""
from pathlib import Path
from collections import Counter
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
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
plan=json.loads((HERE/'independent-replay-plan.json').read_text())
reference_path=HERE/plan['full_reference']
reference=json.loads(reference_path.read_text())
reference_command_path=HERE/"diagnostics/full01/command.json"
reference_command=json.loads(reference_command_path.read_text())
entries=[Path(a)for a in reference_command if isinstance(a,str)and Path(a).suffix==".c" and Path(a).parent==HERE/"case"]
if len(entries)!=1 or entries[0].name!="unit.c":raise RuntimeError("Frozen full01 unit entry mismatch")
entry_relative=entries[0].relative_to(HERE/"case")
if len(reference)!=527:raise RuntimeError('Complete 527-goal reference required')
work=Path(sys.argv[1]).resolve()
if not work.is_relative_to(Path('/tmp'))or work.exists():raise ValueError('Fresh /tmp required')
work.mkdir()
out=HERE/'diagnostics'/sys.argv[2]
out.mkdir(parents=True,exist_ok=False)
case=json.loads((HERE/'case-lock.json').read_text())['files']
inputs=dict(json.loads((MODEL/'float_model_lock.json').read_text())['files'])
inputs.update({str(HERE/p):h for p,h in case.items()})
for p in [HERE/'case-lock.json',HERE/'independent-replay-plan.json',Path(__file__).resolve(),
          MODEL/'float_model_lock.json',reference_path,reference_command_path]:inputs[str(p)]=sha(p)
if any(sha(p)!=h for p,h in inputs.items()):raise RuntimeError('Pinned input drift')
(out/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
source=work/'source'
expected_case={p.removeprefix('case/')for p in case if p.startswith('case/')}
observed_case={str(p.relative_to(HERE/'case'))for p in(HERE/'case').rglob('*')if p.is_file()}
if expected_case!=observed_case:raise RuntimeError('Unexpected case source file set')
shutil.copytree(HERE/'case',source)
copies={str(p.relative_to(HERE/'case')):sha(p)for p in(HERE/'case').rglob('*')if p.is_file()}
if any(sha(source/p)!=h for p,h in copies.items()):raise RuntimeError('Source reconstruction mismatch')
(out/'source-copy.json').write_text(json.dumps(copies,indent=2)+'\n')
command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes','-machdep','gcc_x86_64',
         '-warn-special-float','none','-wp','-wp-rte','-wp-prover','tip,z3,cvc5',
         '-wp-auto-depth','32','-wp-timeout','30','-wp-memlimit','1024','-wp-par','64',
         '-wp-cache','none','-wp-msg-key','prover:pp_task','-wp-out',str(work/'export'),
         '-wp-session',str(work/'session'),'-wp-report-json',str(work/'raw.json'),
         '-wp-fct',','.join(plan['functions']),str(source/entry_relative)]
launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev','--proc','/proc',
          '--unshare-net','--chdir',str(source),*command]
(out/'command.json').write_text(json.dumps(launcher,indent=2)+'\n')
start=time.monotonic()
with(out/'stdout.log').open('w')as log:
    process=subprocess.Popen(launcher,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    try:code=process.wait(timeout=600)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
for name in ['raw.json','session','export','source']:
    p=work/name
    if p.is_file():shutil.copyfile(p,out/name)
    elif p.is_dir():shutil.copytree(p,out/name)
rows=json.loads((out/'raw.json').read_text())if(out/'raw.json').exists()else[]
pending=[r for r in rows if not r['passed']]
key=lambda r:(r['goal'],r['property'],r.get('function'),Path(r['file']).name,r['line'],r['smoke'])
exact=Counter(map(key,rows))==Counter(map(key,reference))
expected={(r['function'],r['property'])for r in plan['negative_pending_exact']}
negative=[]
for r in pending:
    attempts=[p for p in r.get('provers',[])if p['prover'].lower()!='qed']
    exports=[p for p in(out/'export').rglob(r['property']+'_Why3_*.smt2')if p.stat().st_size>0]
    negative.append({'goal':r['goal'],'nonQed_attempts':attempts,
                     'SMT_exports':{str(p.relative_to(out)):sha(p)for p in exports},
                     'actually_attempted_SMT':bool(attempts and exports)})
log=(out/'stdout.log').read_text()
errors=[s for s in ['User Error','Why3 Error','Unknown prover','Operation not permitted','[Failed]',
                   'Export Error','export error','IPC error','cannot create session directory',
                   'Connection refused']if s in log]
unchanged=all(sha(p)==h for p,h in inputs.items())
copy_unchanged=all(sha(source/p)==h for p,h in copies.items())
accepted=(code==0 and exact and len(rows)==len({r['goal']for r in rows})==527
          and len(pending)==3 and {(r['function'],r['property'])for r in pending}==expected
          and all(r['verdict']in{'unknown','timeout'}for r in pending)
          and all(r['actually_attempted_SMT']for r in negative)
          and not errors and unchanged and copy_unchanged)
result={'scope':'independent fresh full01 unit.c source-copy replay, all48body dependencies',
        'entry_relative':str(entry_relative),
        'frozen_unit_sha256':copies['unit.c'],
        'frozen_vector_float_sha256':copies['vector-float.c'],
        'negative_all_prover_attempts_failure_free_established':False,
        'gate_boundary':'scopeaccepted refers positiveclosure+three expected raw unproved controls; strict negativegate distinct and root OOM retained',
        'exit':code,'seconds':round(time.monotonic()-start,3),'passed':len(rows)-len(pending),
        'total':len(rows),'pending':pending,'exact_relocated_goal_multiset':exact,
        'goal_comparison':'goal/property/function/file-basename/line/smoke; only source paths relocated',
        'negative_SMT_attempt_evidence':negative,'execution_errors':errors,
        'all_original_input_pins_unchanged':unchanged,'rebuilt_source_pins_unchanged':copy_unchanged,
        'source_copy_sha_verified_before_and_after':copy_unchanged,'scope_accepted':accepted,
        'whole_kernel_proved':False,'admitted':False,'original_kernel_vc_net_closed':0}
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
raise SystemExit(0 if accepted else 1)
