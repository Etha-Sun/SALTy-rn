import argparse,json,resource,subprocess,time,hashlib
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--input',required=True);p.add_argument('--run-dir',required=True);p.add_argument('--namespace',required=True);p.add_argument('--timeout',type=int,default=900);p.add_argument('--stack-mib',type=int,default=256);p.add_argument('--trace',action='store_true');a=p.parse_args();assert 0<a.timeout<=7200
from paths import PKG, REPO
D=Path(a.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
cmd=[str(REPO/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-exec-info','--no-strategy-gen','--input-file='+str(Path(a.input).resolve()),'--coq-output-dir='+str(D),'--coq-logic-path='+a.namespace,'-slp',str(PKG/'proof/c/MemoryWindow'),'MemWindow']
if a.trace:cmd.remove('--no-exec-info')
def limit():
 resource.setrlimit(resource.RLIMIT_AS,(96*1024**3,96*1024**3))
 resource.setrlimit(resource.RLIMIT_STACK,(a.stack_mib*1024**2,a.stack_mib*1024**2))
t=time.time()
try:
 with (D/'qcp.log').open('w') as f:r=subprocess.run(cmd,cwd=D,stdout=f,stderr=f,timeout=a.timeout,preexec_fn=limit)
 rc=r.returncode
except subprocess.TimeoutExpired:rc=124
(D/'status.json').write_text(json.dumps(dict(command=cmd,rc=rc,seconds=time.time()-t,kind='QCP generation only',whole_kernel_verified=False,input_sha256=hashlib.sha256(Path(a.input).read_bytes()).hexdigest(),output_sha256={f.name:hashlib.sha256(f.read_bytes()).hexdigest() for f in D.glob('*_goal.v')} if rc==0 else {},limits={'timeout_seconds':a.timeout,'address_space_bytes':96*1024**3,'stack_bytes':a.stack_mib*1024**2}),indent=2)+'\n');print('generation rc',rc,flush=True);raise SystemExit(rc)
