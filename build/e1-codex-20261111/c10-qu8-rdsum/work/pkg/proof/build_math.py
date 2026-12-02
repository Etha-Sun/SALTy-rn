import argparse,concurrent.futures,json,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
PKG=Path(__file__).resolve().parents[1];WORK=PKG.parent;REPO=__import__('paths').REPO;RUN=Path(a.run_dir).resolve();RUN.mkdir(parents=True,exist_ok=False)
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6.4';ENV=REPO/'.local/qcp/env-exec.sh';FLAGS=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
(RUN/'rvv').mkdir();shutil.copy2(LIB/'rvv/RvvModel.v',RUN/'rvv/RvvModel.v');shutil.copy2(PKG/'proof/coq/RvvBatch.v',RUN/'RvvBatch.v')
flags=FLAGS+['-Q',str(RUN),'C10','-Q',str(RUN/'rvv'),'VektoRvv']
records=[]
def run(file):
 cmd=[str(ENV),*flags,file];t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(32*1024**3,32*1024**3))
 try:r=subprocess.run(cmd,cwd=RUN,capture_output=True,text=True,timeout=600,preexec_fn=limit);rc=r.returncode;out=r.stdout+r.stderr
 except subprocess.TimeoutExpired:rc=124;out='TIMEOUT'
 (RUN/(Path(file).stem+'.log')).write_text(out);records.append(dict(command=cmd,rc=rc,seconds=time.time()-t));(RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,commands=records),indent=2)+'\n');print(file,rc,flush=True)
 if rc:raise SystemExit(rc)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:list(ex.map(run,['rvv/RvvModel.v']))
run('RvvBatch.v')
