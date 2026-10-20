"""Separate solver comparison on unchanged exact tasks and primary controls.

Does not alter model/Why3 locks and cannot admit a Frama-C candidate.
"""
from pathlib import Path
import concurrent.futures
import hashlib
import json
import subprocess
import sys
import time

HERE=Path(__file__).resolve().parent
solver=Path(sys.argv[1]).resolve()
name=sys.argv[2]
if not solver.is_file():raise ValueError('Exact solver executable required')
out=HERE/'diagnostics'/name
out.mkdir(parents=True,exist_ok=False)
v3=HERE.parent/'word-lane-prototype-v3'
inverse=(v3/'diagnostics/inverse-isolation01/globals-export/bytes_acsl-bits_fabs/'
         'lemma_inverse_non_nan_Why3_Z3_4_12_5.smt2')
controls=HERE.parent/'f16-relational-interface-review'
cases=[('exact_inverse',inverse,'unsat'),
       ('nan_store_witness',controls/'nan-store-sign-witness.smt2','sat'),
       ('non_nan_bv_uniqueness',controls/'nonnan-store-uniqueness.smt2','unsat')]
false=out/'false-property-negation.smt2'
false.write_text('; False property must NOT be proved: negate it for SAT checking.\n(assert (not false))\n(check-sat)\n')
cases.append(('false_property',false,'sat'))
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
inputs={str(p):sha(p) for _,p,_ in cases}
inputs[str(solver)]=sha(solver)
(out/'inputs.json').write_text(json.dumps(inputs,indent=2)+'\n')
version=subprocess.run([str(solver),'-version'],text=True,capture_output=True,timeout=10)
(out/'version.txt').write_text(version.stdout+version.stderr)
def run(case):
    label,p,expected=case
    command=[str(solver),'-smt2','-T:30','-memory:1024',str(p)]
    start=time.monotonic()
    try:
        proc=subprocess.run(command,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                            timeout=40)
        code,stdout=proc.returncode,proc.stdout
    except subprocess.TimeoutExpired as exc:
        code,stdout=124,str(exc.stdout)
    (out/(label+'.stdout')).write_text(stdout)
    actual=stdout.splitlines()[0] if stdout.splitlines() else ''
    return {'case':label,'command':command,'exit':code,'expected':expected,'actual':actual,
            'matches':code==0 and actual==expected,'seconds':round(time.monotonic()-start,3)}
with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
    results=list(pool.map(run,cases))
result={'scope':'Unchanged exact SMT solver comparison only, not candidate acceptance',
        'solver_version':version.stdout.strip(),'results':results,
        'inputs_unchanged':all(sha(p)==h for p,h in inputs.items()),
        'whole_kernel_proved':False,'original_kernel_vc_net_closed':0}
(out/'result.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
