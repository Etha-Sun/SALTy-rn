#!/usr/bin/env python3
import argparse,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4';TOOL=P/'tools-vendor/rvv_ptr_lower'
a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);args=a.parse_args();D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);records=[]
def run(label,cmd):
 cmd=list(map(str,cmd));t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=300,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(R),ZIG_GLOBAL_CACHE_DIR=str(D/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(D/'zig-local')))
 (D/(label+'.log')).write_text(r.stdout+r.stderr);records.append(dict(command=cmd,rc=r.returncode,seconds=time.monotonic()-t))
 if r.returncode:raise RuntimeError(label)
error=None
try:
 for side,isa in [('A-neon','neon'),('Bopt-rvv','rvv')]:
  run('lower-'+isa,[sys.executable,TOOL/'rvv_ptr_lower.py',P/f'impl/qs8-rsum.{side}.c','--isa',isa,'--config',TOOL/'config.json','--entry','test_'+isa,'--out-dir',D/isa])
 native=D/'neon/qs8-rsum.A-neon.normalized.c'
 front=(P/'proof/preprocess/neon_source.c').read_text()+'\n#include "'+str(native)+'"\n'
 (D/'neon-front.c').write_text(front)
 run('preprocess-neon',['gcc','-E','-P','-I'+str(L/'neon'),D/'neon-front.c','-o',D/'neon-original.i'])
 run('xc-neon',[sys.executable,TOOL/'rvv_ptr_lower.py',D/'neon-original.i','--isa','neon','--preprocessed','--config',TOOL/'config-neon-xc.json','--entry','test_neon','--out-dir',D/'xc'])
 text=(D/'xc/neon-original.normalized.c').read_text();fn=text[text.index('void test_neon('):]
 (D/'xc/native.c').write_text('#include "qcp_neon_ptr_ops.h"\n'+fn)
 assert 'qcp_copy_int16x8_t(' in fn and 'qcp_copy_int32x4_t(' in fn
 assert not any(line.lstrip().startswith('#define qcp_copy_') for line in fn.splitlines())
except Exception as e:error=str(e)
st=dict(command=[sys.executable,*sys.argv],records=records,error=error,prepared=error is None,partial=True,whole_kernel_verified=False,rc=1 if error else 3,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print(json.dumps(dict(rc=st['rc'],error=error)));sys.exit(st['rc'])
