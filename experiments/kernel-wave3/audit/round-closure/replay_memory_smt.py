"""Replay exact original failed SMT tasks; no source or formula edits."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import shutil
import subprocess
import time

here=Path(__file__).resolve().parent
source=here/'diagnostics/root-round-closure01/.build/bytes_extensions_acsl-bits'
out=here/'diagnostics/output-range-memory02'
out.mkdir(exist_ok=False)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
solvers=Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/handoff-solvers/.build/bin')
goal='bytes_extensions_acsl-bits_equivalent_call_proof_output_range_requires_5_part4'
old=json.loads((here/'diagnostics/root-round-closure01/raw.json').read_text())
target=[r for r in old if r['goal']==goal]
assert len(target)==1 and target[0]['verdict']=='failed'
prlimit=shutil.which('prlimit')
assert prlimit
def run(solver,suffix,flags):
    task=source/('equivalent_call_proof_output_range_requires_5_part4_Why3_'+suffix+'.smt2')
    snapshot=out/(solver+'.smt2');shutil.copyfile(task,snapshot)
    command=[prlimit,'--as=4294967296','--',str(solvers/solver),*flags,str(snapshot)]
    pins={str(p):sha(p) for p in [task,solvers/solver,Path(__file__)]}
    (out/(solver+'-command.json')).write_text(json.dumps(command,indent=2)+'\n')
    start=time.monotonic()
    with (out/(solver+'.log')).open('w') as stream:
        try:code=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,timeout=40).returncode
        except subprocess.TimeoutExpired:code=124
    text=(out/(solver+'.log')).read_text()
    return solver,{'exit':code,'seconds':time.monotonic()-start,
                   'verdicts':[line for line in text.splitlines() if line in {'sat','unsat','unknown','timeout'}],
                   'inputs':pins,'inputs_unchanged':all(sha(Path(p))==h for p,h in pins.items())}
with ThreadPoolExecutor(max_workers=2) as pool:
    jobs=[pool.submit(run,'z3','Z3_4_12_5',['-smt2','-st','-T:30','-memory:4096']),
          pool.submit(run,'cvc5','CVC5_1_2_1',['--lang=smt2','--tlimit-per=30000','--stats'])]
    results=dict(job.result() for job in jobs)
record={'goal':target[0],'memory_limit_MiB':4096,'results':results,
        'scope':'Original exported goal diagnostic. No whole-kernel result inferred.',
        'formula_changed':False,'admitted':False}
(out/'status.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
