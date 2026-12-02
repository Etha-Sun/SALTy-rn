"""Finite development compilation against a previously checked model directory.
This is not a kernel gate. The final gate rebuilds every dependency from empty.
"""
from pathlib import Path
import argparse
import json
import hashlib
import shutil
import subprocess
import time

def main():
    a=argparse.ArgumentParser(description=__doc__)
    a.add_argument('source',type=Path);a.add_argument('--model-run',type=Path,required=True)
    a.add_argument('--run-dir',type=Path,required=True);a.add_argument('--jobs',type=int,default=32)
    args=a.parse_args(); assert args.jobs==32
    pkg=Path(__file__).resolve().parents[1];rd=args.run_dir.resolve()
    assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
    src=args.source.resolve();dst=rd/src.name;shutil.copyfile(src,dst)
    p=__import__('paths').ledger(pkg)['pinned_tools']
    for item in p.values():
        assert hashlib.sha256(Path(item['path']).read_bytes()).hexdigest()==item['sha256']
    flags=json.loads(Path(p['coq_flags']['path']).read_text())['flags']
    for n in ['NeonLib','VektoRvv','MaxPool']:flags+=['-Q',str(args.model_run.resolve()/n),n]
    cmd=[p['env_exec']['path'],p['prlimit']['path'],'--as=34359738368','--',*flags,str(dst)]
    t=time.monotonic()
    with (rd/'coqc.stdout').open('w')as out,(rd/'coqc.stderr').open('w')as err:
        try:q=subprocess.run(cmd,cwd=rd,stdout=out,stderr=err,timeout=120);rc=q.returncode
        except subprocess.TimeoutExpired:rc=124
    (rd/'status.json').write_text(json.dumps(dict(scope='development source compilation only',
        partial=True,whole_kernel_verified=False,jobs=32,argv=cmd,cwd=str(rd),
        returncode=rc,timeout_seconds=120,seconds=time.monotonic()-t),indent=2)+'\n')
    print(rc,(rd/'coqc.stderr').read_text()[-2000:])
    return rc or 3
if __name__=='__main__':raise SystemExit(main())
