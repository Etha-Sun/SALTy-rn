#!/usr/bin/env python3
"""Reproduce absent floor contract and bounded diagnostic interface. No floor theorem claimed."""
import argparse,json,subprocess,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);args=a.parse_args();D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False)
src='''typedef unsigned long long size_t;
double floor(double);
int batch_count(size_t rows)
/*@ Require 0 < rows && rows <= 16777216 && emp
    Ensure 0 < __return && emp */
{ int num_batches = floor((rows + 251) / 252); return num_batches; }
'''
(D/'original.c').write_text(src)
rcs=[];rec=[]
for n in ('original',):
 cmd=['timeout','60',str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(D/(n+'.c')),'--coq-output-dir='+str(D/n),'--coq-logic-path=FloorProbe']
 t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True);(D/(n+'.log')).write_text(r.stdout+r.stderr)
 rec.append(dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t));rcs.append(r.returncode)
 expected=r.returncode==1 and 'Cannot find the function spec name anonymous for function floor' in r.stdout+r.stderr
(D/'status.json').write_text(json.dumps(dict(expected_missing_contract_observed=expected,records=rec,whole_kernel_verified=False),indent=2)+'\n')
print('expected missing floor contract:',expected);raise SystemExit(0 if expected else 1)
