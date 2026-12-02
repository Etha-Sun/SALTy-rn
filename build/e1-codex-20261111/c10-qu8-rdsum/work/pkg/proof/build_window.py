import argparse,concurrent.futures,json,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',required=True);a=p.parse_args();assert a.jobs==32
PKG=Path(__file__).resolve().parents[1];WORK=PKG.parent;REPO=__import__('paths').REPO;RUN=Path(a.run_dir).resolve();RUN.mkdir(parents=True,exist_ok=False)
for f in (PKG/'proof/coq/Core').glob('*.v'):shutil.copy2(f,RUN/f.name)
ENV=REPO/'.local/qcp/env-exec.sh';FLAGS=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[]
def run(file):
 cmd=[str(ENV),*FLAGS,'-Q',str(RUN),'Qu8Rdsum',file];t=time.time()
 def limit():resource.setrlimit(resource.RLIMIT_AS,(32*1024**3,32*1024**3))
 r=subprocess.run(cmd,cwd=RUN,capture_output=True,text=True,timeout=600,preexec_fn=limit);(RUN/(Path(file).stem+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,rc=r.returncode,seconds=time.time()-t));(RUN/'status.json').write_text(json.dumps(dict(jobs=a.jobs,whole_kernel_verified=False,commands=records),indent=2)+'\n');print(file,r.returncode,flush=True)
 if r.returncode:raise SystemExit(r.returncode)
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as ex:list(ex.map(run,['Model.v']))
run('MemoryModel.v');run('ArrayWindow.v')
