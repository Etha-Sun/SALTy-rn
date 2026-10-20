"""Fetch a hash-verified official solver in an isolated cache, replay unchanged SMT."""
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
import shutil
import subprocess
import time
import urllib.request
import zipfile

here=Path(__file__).resolve().parent
out=here/'solver-comparison01'
out.mkdir(exist_ok=False)
cache=here/'.build/z3-5.3.1-comparison'
cache.mkdir(parents=True,exist_ok=False)
url='https://github.com/Z3Prover/z3/releases/download/z3-5.3.1/z3_solver-5.3.1.0-py3-none-manylinux_2_27_x86_64.whl'
expected='3e2e00bc80e776849d917daa194f33759ffa61d6528a859cfc4923ee3277a386'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
wheel=cache/'solver.whl'
record={'url':url,'expected_sha256':expected,
        'official_digest_source':'https://github.com/Z3Prover/z3/releases/expanded_assets/z3-5.3.1',
        'scope':'Independent solver comparison only. Existing model/driver/Why3 pins unchanged.',
        'admitted':False}
try:
    with urllib.request.urlopen(url,timeout=60) as source, wheel.open('wb') as dest:
        shutil.copyfileobj(source,dest)
    record['actual_sha256']=sha(wheel)
    if record['actual_sha256']!=expected:raise RuntimeError('Release digest mismatch')
    with zipfile.ZipFile(wheel) as archive:
        for member in archive.infolist():
            target=(cache/member.filename).resolve()
            if not target.is_relative_to(cache.resolve()):raise RuntimeError('Invalid archive path')
        archive.extractall(cache)
    matches=list(cache.rglob('bin/z3'))
    if len(matches)!=1:raise RuntimeError('Expected one Z3 executable')
    z3=matches[0];z3.chmod(0o755)
    record.update(executable=str(z3),executable_sha256=sha(z3),
                  version=subprocess.check_output([str(z3),'-version'],text=True).strip())
    base=here.parent/'f16-round/word-lane-prototype-v3/diagnostics'
    tasks={
      'inverse':base/'inverse-isolation01/globals-export/bytes_acsl-bits_fabs/lemma_inverse_non_nan_Why3_Z3_4_12_5.smt2',
      'unique':base/'exact-z3-v2/export/bytes_acsl-bits_fabs/wl_nonnan_unique_ensures_Why3_Z3_4_12_5.smt2',
      'false':base/'inverse-isolation01/controls-export/bytes_acsl-bits_fabs/inverse_wrong_false_ensures_Why3_Z3_4_12_5.smt2',
      'boundary':base/'inverse-isolation01/controls-export/bytes_acsl-bits_fabs/inverse_boundary_control_ensures_Why3_Z3_4_12_5.smt2'}
    old=Path('/srv/home/yuechunsun/tools/lean/build/shim-c/experiments/shim-c-v2/handoff-solvers/.build/bin/z3')
    def run(item):
        version,name,solver,task=item
        directory=out/(version+'-'+name);directory.mkdir()
        shutil.copyfile(task,directory/'task.smt2')
        before=sha(task)
        command=[str(solver),'-smt2','-st','-T:30','-memory:4096',str(directory/'task.smt2')]
        (directory/'command.json').write_text(json.dumps(command,indent=2)+'\n')
        start=time.monotonic()
        with (directory/'stdout.log').open('w') as stream:
            try: code=subprocess.run(command,stdout=stream,stderr=subprocess.STDOUT,timeout=40).returncode
            except subprocess.TimeoutExpired:code=124
        text=(directory/'stdout.log').read_text()
        return version+'-'+name,{'exit':code,'seconds':time.monotonic()-start,
               'verdicts':[line for line in text.splitlines() if line in {'sat','unsat','unknown','timeout'}],
               'task_sha256':before,'task_unchanged':sha(task)==before}
    jobs=[(version,name,solver,task) for version,solver in [('old',old),('new',z3)] for name,task in tasks.items()]
    with ThreadPoolExecutor(max_workers=4) as pool:record['results']=dict(pool.map(run,jobs))
except Exception as error:
    record['environment_error']=str(error)
(out/'result.json').write_text(json.dumps(record,indent=2)+'\n')
print(json.dumps(record))
