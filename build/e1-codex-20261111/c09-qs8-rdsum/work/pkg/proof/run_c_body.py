#!/usr/bin/env python3
import argparse,hashlib,json,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--input',required=True);a.add_argument('--run-dir',required=True);a.add_argument('--namespace',required=True);a.add_argument('--timeout',type=int,default=900);a.add_argument('--memory-gib',type=int,default=32);a.add_argument('--trace',action='store_true');args=a.parse_args();assert 1<=args.timeout<=7200 and args.memory_gib<=96
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);src=Path(args.input).resolve();sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
cmd=['timeout','--kill-after=5s',str(args.timeout),'prlimit','--as='+str(args.memory_gib*1024**3),'--',str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(src),'--coq-output-dir='+str(D),'--coq-logic-path='+args.namespace,'-slp',str(P/'proof/c/ReadMap'),'RdsumStrategies']
if args.trace:cmd.remove('--no-exec-info')
initial_input_sha256=sha(src);initial_strategy_sha256=sha(P/'proof/c/ReadMap/rdsum.strategies')
t=time.monotonic()
with (D/'qcp.log').open('w') as f:r=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT)
status=dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t,input=str(src),input_sha256=initial_input_sha256,strategy_sha256=initial_strategy_sha256,input_unchanged=sha(src)==initial_input_sha256,strategy_unchanged=sha(P/'proof/c/ReadMap/rdsum.strategies')==initial_strategy_sha256,generation_complete=r.returncode==0,whole_kernel_verified=False,partial=True)
(D/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(json.dumps(status));raise SystemExit(3 if r.returncode==0 else 1)
