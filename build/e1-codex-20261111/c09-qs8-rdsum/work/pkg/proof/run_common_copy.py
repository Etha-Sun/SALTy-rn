"""Run the byte-identical published common checker from a writable private copy."""
import argparse, hashlib, json, os, shutil, stat, subprocess, sys
from pathlib import Path
sys.dont_write_bytecode=True
from environment import repo_root
P=Path(__file__).resolve().parents[1]
REPO=repo_root(P)
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6.7'
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,required=True);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
R=Path(a.run_dir).resolve();R.mkdir(parents=True,exist_ok=False)
source=LIB/'common';private=R/'library'
shutil.copytree(source,private,ignore=shutil.ignore_patterns('__pycache__','*.vo','*.vos','*.vok','*.glob','.*.aux','*.cache'))
pins={}
for f in private.rglob('*'):
 if f.is_file():
  assert f.read_bytes()==(source/f.relative_to(private)).read_bytes(),f
  pins[str(f.relative_to(private))]=hashlib.sha256(f.read_bytes()).hexdigest()
  f.chmod(f.stat().st_mode|stat.S_IWUSR)
 elif f.is_dir():f.chmod(f.stat().st_mode|stat.S_IWUSR|stat.S_IXUSR)
private.chmod(private.stat().st_mode|stat.S_IWUSR|stat.S_IXUSR)
cmd=[sys.executable,str(private/'check.py'),'--jobs','32','--run-dir',str(R/'run'),'--repo-root',str(REPO)]
with (R/'published-check.log').open('w') as log:
 rc=subprocess.run(cmd,cwd=R,stdout=log,stderr=subprocess.STDOUT,timeout=1800).returncode
(R/'status.json').write_text(json.dumps(dict(jobs=a.jobs,rc=rc,partial=bool(rc),whole_kernel_verified=False,
 scope='published common-library proof and real-libm differential tests only',command=cmd,
 source_sha256=pins,only_copy_metadata_changed=True),indent=2)+'\n')
raise SystemExit(rc)
