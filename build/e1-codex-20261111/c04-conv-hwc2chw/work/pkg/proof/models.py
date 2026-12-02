#!/usr/bin/env python3
"""Fresh source build of the mathematical models only, configured with 32 jobs.
No C refinement credit. Direct CLI returns 3 on success (overall partial).
"""
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

PKG = Path(__file__).resolve().parents[1]
from paths import ROOT, external
LIB = ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'


def run(run_dir, jobs=32):
    assert jobs == 32
    rd = Path(run_dir).resolve()
    assert not rd.exists() or not any(rd.iterdir()), 'models run directory must be empty'
    rd.mkdir(parents=True,exist_ok=True)
    files = [('neon','NeonLib.v',LIB/'neon/NeonLib.v'),
             ('rvv','RvvModel.v',LIB/'rvv/RvvModel.v'),
             ('spec','Model.v',PKG/'spec/Model.v'),
             ('spec','Memory.v',PKG/'spec/Memory.v'),
             ('bridge','Cex.v',PKG/'proof/bridge/Cex.v'),
             ('spec','StructsNeon.v',PKG/'proof/coq/StructsNeon.v'),
             ('spec','AssumptionsNames.v',PKG/'proof/coq/AssumptionsNames.v')]
    for sub,name,source in files:
        (rd/sub).mkdir(exist_ok=True)
        shutil.copyfile(source,rd/sub/name)
    flags = json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    extra = ['-R',str(rd/'neon'),'NeonLib','-R',str(rd/'rvv'),'VektoRvv',
             '-R',str(rd/'spec'),'C04Spec','-R',str(rd/'bridge'),'C04Bridge']
    records = {}
    def compile_one(item):
        sub,name,_=item
        command = ['/usr/bin/prlimit','--as=17179869184','--core=0:0','--',
                   '/usr/bin/timeout','300',str(ROOT/'.local/qcp/env-exec.sh'),*flags,*extra,str(rd/sub/name)]
        t=time.monotonic()
        p=subprocess.run(command,cwd=rd,capture_output=True,text=True,timeout=330)
        label=sub+'-'+name
        (rd/(label+'.stdout')).write_text(p.stdout)
        (rd/(label+'.stderr')).write_text(p.stderr)
        record=dict(argv=command,cwd=str(rd),rc=p.returncode,seconds=round(time.monotonic()-t,3),
                    source_sha256=hashlib.sha256((rd/sub/name).read_bytes()).hexdigest())
        return label,record,p.stdout,p.stderr
    for batch in [files[:2],[files[2]],files[3:]]:
        with ThreadPoolExecutor(max_workers=jobs) as pool:
            results=list(pool.map(compile_one,batch))
        for label,rec,stdout,stderr in results:
            records[label]=rec
            (rd/'commands.json').write_text(json.dumps(records,indent=2)+'\n')
            if rec['rc']:
                raise RuntimeError(label+':\n'+'\n'.join((stdout+stderr).splitlines()[-40:]))
            if 'addr_of_arrow_field_inv' in stdout:
                raise RuntimeError('Forbidden axiom in model assumptions')
    return dict(scope='model only; C bodies not proved',partial=True,jobs=jobs,commands=records)


if __name__=='__main__':
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--jobs',type=int,choices=[32],default=32)
    p.add_argument('--run-dir',type=Path,required=True)
    a=p.parse_args()
    try:
        r=run(a.run_dir,a.jobs)
        (a.run_dir/'model-status.json').write_text(json.dumps(r,indent=2)+'\n')
        print('MODEL CHECK PASSED; overall partial, rc=3')
        sys.exit(3)
    except Exception as e:
        print(str(e),file=sys.stderr)
        sys.exit(1)
