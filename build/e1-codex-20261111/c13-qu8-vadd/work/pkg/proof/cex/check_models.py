#!/usr/bin/env python3
"""Fresh compile of the pinned two libraries and c13 arithmetic facts. Partial."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[2]
REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6'
ENV=REPO/'.local/qcp/env-exec.sh'

def limit(): resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def sha(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()

def main():
    p=argparse.ArgumentParser(); p.add_argument('--jobs',type=int,default=32); p.add_argument('--run-dir',required=True)
    a=p.parse_args(); rd=Path(a.run_dir).resolve()
    if rd.exists() and any(rd.iterdir()): p.error('run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    status={'argv':[sys.executable]+sys.argv,'cwd':str(Path.cwd()),'partial':True,'kernel_proved':False,
            'jobs':a.jobs,'commands':[],'pins':{},'kind':'fresh-model-arithmetic-check'}
    start=time.time(); rc=1
    try:
        for source,dest in [(LIB/'neon/NeonLib.v',rd/'neon/NeonLib.v'),
                            (LIB/'neon/NeonLibFacts.v',rd/'neon/NeonLibFacts.v'),
                            (LIB/'neon/NeonLibLengths.v',rd/'neon/NeonLibLengths.v'),
                            (LIB/'rvv/RvvModel.v',rd/'rvv/RvvModel.v'),
                            (PKG/'spec/Quantized.v',rd/'spec/Quantized.v'),
                            (PKG/'spec/LaneBridge.v',rd/'spec/LaneBridge.v'),
                            (PKG/'spec/Casts.v',rd/'spec/Casts.v'),
                            (PKG/'spec/MemoryFacts.v',rd/'spec/MemoryFacts.v'),
                            (PKG/'spec/ScalarBridge.v',rd/'spec/ScalarBridge.v'),
                            (PKG/'spec/ListBridge.v',rd/'spec/ListBridge.v'),
                            (PKG/'spec/Termination.v',rd/'spec/Termination.v'),
                            (PKG/'proof/cex/Chains.v',rd/'Chains.v')]:
            dest.parent.mkdir(parents=True,exist_ok=True); shutil.copyfile(source,dest)
            status['pins'][str(source)]=sha(source)
        for f in [ENV, REPO/'.local/qcp/runtime/coq-flags.json',REPO/'.local/qcp/coq-8.20.1/bin/coqc']:
            status['pins'][str(f)]=sha(f)
        extra=['-Q',str(rd/'neon'),'NeonLib','-Q',str(rd/'rvv'),'VektoRvv','-Q',str(rd/'spec'),'C13']
        def compile_one(path):
            cmd=list(map(str,[ENV]+flags+extra+[path])); t=time.time()
            r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=900,preexec_fn=limit)
            log=rd/(Path(path).stem+'.log'); log.write_text(r.stdout+r.stderr)
            status['commands'].append({'argv':cmd,'rc':r.returncode,'seconds':time.time()-t,'log':str(log)})
            if r.returncode: raise RuntimeError(str(log))
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            list(pool.map(compile_one,[rd/'neon/NeonLib.v',rd/'rvv/RvvModel.v',rd/'spec/Quantized.v']))
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            list(pool.map(compile_one,[rd/'neon/NeonLibFacts.v',rd/'neon/NeonLibLengths.v',rd/'Chains.v']))
        compile_one(rd/'spec/LaneBridge.v')
        compile_one(rd/'spec/Casts.v')
        compile_one(rd/'spec/MemoryFacts.v')
        compile_one(rd/'spec/ScalarBridge.v')
        compile_one(rd/'spec/ListBridge.v')
        compile_one(rd/'spec/Termination.v')
        log=(rd/'Chains.log').read_text()
        assert log.count('Closed under the global context')==7, log[-1000:]
        assert (rd/'LaneBridge.log').read_text().count('Closed under the global context')==5
        assert (rd/'ScalarBridge.log').read_text().count('Closed under the global context')==5
        assert (rd/'Casts.log').read_text().count('Closed under the global context')==4
        status['arithmetic_proved']=True; status['closed_assumption_blocks']=28; rc=3
    except Exception as e: status['error']=str(e)
    finally:
        status['rc']=rc; status['seconds']=time.time()-start
        (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    return rc
if __name__=='__main__': sys.exit(main())
