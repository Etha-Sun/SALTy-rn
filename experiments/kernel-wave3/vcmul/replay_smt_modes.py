"""Compare solver heuristics on an unchanged exported VC; no kernel admission."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import subprocess
import time

here = Path(__file__).resolve().parent
out = here / 'smt-modes01'
out.mkdir(exist_ok=False)
task = here.parent / 'diagnostic-packets/vcmul-entry-v3/smt/equivalent_loop_invariant_memory_a_entry_valid_2_established_Why3_Z3_4_12_5.smt2'
z3 = Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/handoff-solvers/.build/bin/z3')
sha = lambda path: hashlib.sha256(path.read_bytes()).hexdigest()
pins = {str(p.resolve()): sha(p) for p in [task,z3,Path(__file__)]}
def run(item):
    name, parameter = item
    command = [str(z3), '-smt2', '-st', '-T:30', '-memory:4096', parameter, str(task)]
    (out/(name+'-command.json')).write_text(json.dumps(command,indent=2)+'\n')
    start = time.monotonic()
    with (out/(name+'.log')).open('w') as stream:
        try:
            result = subprocess.run(command, stdout=stream, stderr=subprocess.STDOUT, timeout=40)
            code = result.returncode
        except subprocess.TimeoutExpired:
            code = 124
    text = (out/(name+'.log')).read_text()
    return name, {'exit':code, 'seconds':time.monotonic()-start,
                  'verdicts':[line for line in text.splitlines() if line in {'sat','unsat','unknown'}]}
with ThreadPoolExecutor(max_workers=2) as pool:
    results = dict(pool.map(run, [('mbqi-only','smt.ematching=false'),
                                 ('instance-cap','smt.qi.max_instances=1000')]))
record = {'results':results, 'inputs':pins,
          'inputs_unchanged':all(sha(Path(path))==digest for path,digest in pins.items()),
          'formula_changed':False, 'assertions_removed':False,
          'scope':'Solver diagnostic only; not a proof of C semantics or a C counterexample.',
          'admitted':False}
(out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
