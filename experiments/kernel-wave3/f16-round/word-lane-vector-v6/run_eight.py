"""Bounded new vector word-lane shim body scope; original kernel untouched."""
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
if not work.is_relative_to(Path('/tmp')) or work.exists():raise ValueError('Fresh /tmp required')
work.mkdir()
out=HERE/'diagnostics'/sys.argv[2]
out.mkdir(parents=True,exist_ok=False)
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
case=json.loads((HERE/'case-lock.json').read_text())['files']
if any(sha(HERE/p)!=h for p,h in case.items()):raise RuntimeError('Frozen case drift')
inputs=dict(json.loads((MODEL/'float_model_lock.json').read_text())['files'])
inputs.update({str(HERE/p):h for p,h in case.items()})
inputs[str(HERE/'case-lock.json')]=sha(HERE/'case-lock.json')
for p in [HERE/'integer-functions.json',HERE/'diagnostics/inventory01/raw.json',Path(__file__).resolve()]:inputs[str(p)]=sha(p)
inputs[str(MODEL/'float_model_lock.json')]=sha(MODEL/'float_model_lock.json')
if any(sha(p)!=h for p,h in inputs.items()):raise RuntimeError('Model drift')
(out/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
functions=['vst1_u16', 'vst1q_u16', 'vst1_lane_u16', 'vst1_lane_u32', 'vreinterpret_u32_u16', '__riscv_vse16_v_u16m4', 'proof_uint16_bytes', 'proof_uint32_half_bytes']
reference=[r for r in json.loads((HERE/'diagnostics/inventory01/raw.json').read_text())if r['function']in functions]
from collections import Counter
key=lambda r:(r['goal'],r['property'],r['function'],Path(r['file']).name,r['line'],r['smoke'])
command=[sys.executable,str(MODEL/'frama-c.py'),'-wp-model','Bytes','-machdep','gcc_x86_64',
         '-warn-special-float','none','-wp','-wp-rte','-wp-prover','tip,z3,cvc5',
         '-wp-timeout','30','-wp-memlimit','1024','-wp-par','64','-wp-auto-depth','32','-wp-cache','none',
         '-wp-msg-key','prover:pp_task','-wp-out',str(work/'export'),
         '-wp-report-json',str(work/'raw.json'),'-wp-session',str(work/'session'),
         '-wp-fct',','.join(functions),str(HERE/'case/unit.c')]
launcher=['bwrap','--ro-bind','/','/','--bind','/tmp','/tmp','--dev','/dev','--proc','/proc',
          '--unshare-net','--chdir',str(HERE/'case'),*command]
(out/'command.json').write_text(json.dumps(launcher,indent=2)+'\n')
start=time.monotonic()
with (out/'stdout.log').open('w')as log:
    process=subprocess.Popen(launcher,stdout=log,stderr=subprocess.STDOUT,start_new_session=True)
    try:code=process.wait(timeout=600)
    except subprocess.TimeoutExpired:
        os.killpg(process.pid,signal.SIGKILL);process.wait();code=124
rows=json.loads((work/'raw.json').read_text())if(work/'raw.json').exists()else[]
if (work/'raw.json').exists():shutil.copyfile(work/'raw.json',out/'raw.json')
if (work/'session').exists():shutil.copytree(work/'session',out/'session')
if (work/'export').exists():shutil.copytree(work/'export',out/'export')
pending=[r for r in rows if not r['passed']]
log=(out/'stdout.log').read_text()
errors=[e for e in ['User Error','Why3 Error','Unknown prover','Operation not permitted','[Failed]',
                    'Export Error','export error','IPC error','cannot create session directory','Connection refused']if e in log]
expected={('wrong_false','wrong_false_ensures'),('wrong_nan_inverse','wrong_nan_inverse_ensures'),('wrong_ar_raw_nan_sign','wrong_ar_raw_nan_sign_ensures')}
unchanged=all(sha(p)==h for p,h in inputs.items())
negative_evidence=[]
for row in pending:
    attempts=[p for p in row.get("provers",[])if p["prover"].lower()!="qed"]
    exports=list((out/"export").rglob(row['goal'].removeprefix('bytes_acsl-bits_fabs_')+'_Why3_*.smt2'))
    negative_evidence.append({"goal":row["goal"],"actual_nonQed_attempts":attempts,
                              "SMT_exports":{str(p.relative_to(out)):sha(p)for p in exports},
                              "actually_attempted_SMT":bool(attempts and exports)})
exact=Counter(map(key,rows))==Counter(map(key,reference))
accepted=(code==0 and exact and len(rows)==len({r["goal"]for r in rows})==115 and len(pending)==0 and not errors and unchanged
          
          and all(r['verdict']in{'unknown','timeout'}for r in pending)
          and all(e['actually_attempted_SMT']for e in negative_evidence))
result={'scope':'eightbody store/pack/mathhelper diagnostic, full37body stillrequired',
        'exact_inventory_goal_multiset':exact,'selected_functions':functions,
        'exit':code,'seconds':round(time.monotonic()-start,3),'passed':len(rows)-len(pending),
        'total':len(rows),'pending':pending,'execution_errors':errors,'inputs_unchanged':unchanged,
        'scope_accepted':accepted,'pending_SMT_attempt_evidence':negative_evidence,'arbitrary_nonNaN_word_roundtrip_proved':False,
        'new_C_variant':True,'inverse_helper_assumed':False,
        'whole_kernel_proved':False,'original_kernel_vc_net_closed':0}
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
raise SystemExit(0 if accepted else 1)
