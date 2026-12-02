#!/usr/bin/env python3
"""Frozen native A -> R53 -> proof frontend preprocessing -> NEON X-C."""
import argparse, hashlib, json, re, subprocess, sys, time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P)
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);args=a.parse_args()
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);records=[]
tool=P/'tools/rvv_ptr_lower/rvv_ptr_lower.py';lib=R/'build/e2e3-workers-20261106/intrinsics-v1.6.7'
def run(label,cmd):
 cmd=list(map(str,cmd));start=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True)
 (D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(label=label,command=cmd,rc=r.returncode,seconds=time.monotonic()-start))
 if r.returncode:raise RuntimeError(label)
try:
 run('native',[sys.executable,tool,P/'impl/qs8-rdsum.A-neon.c','--isa','neon','--config',P/'tools/rvv_ptr_lower/config.json','--entry','test_neon','--out-dir',D/'native'])
 native=D/'native/qs8-rdsum.A-neon.normalized.c';text=native.read_text()
 assert len(re.findall(r'\bqcp_floor_u64\s*\(',text))==1 and 'qcp_floor_i64' not in text
 front=(P/'proof/preprocess/neon_source.c').read_text()
 front,n=re.subn(r'#include "../../impl/qs8-rdsum.A-neon.c"',lambda m:'#include "'+str(native)+'"',front);assert n==1
 (D/'frontend.c').write_text(front)
 run('preprocess',['cc','-E','-P','-I'+str(lib/'neon'),D/'frontend.c','-o',D/'neon-original.i'])
 run('xc',[sys.executable,tool,D/'neon-original.i','--isa','neon','--preprocessed','--config',P/'tools/rvv_ptr_lower/config-neon-xc.json','--entry','test_neon','--out-dir',D/'xc'])
 rc=0
except Exception as e:
 rc=1;(D/'error.txt').write_text(str(e)+'\n')
(D/'status.json').write_text(json.dumps(dict(command=[sys.executable,*sys.argv],records=records,preparation_passed=rc==0,partial=True,whole_kernel_verified=False,rc=rc or 3,original_sha256=hashlib.sha256((P/'impl/qs8-rdsum.A-neon.c').read_bytes()).hexdigest()),indent=2)+'\n')
sys.exit(rc or 3)
