#!/usr/bin/env python3
"""Compile fresh shared models and local numerical definitions (partial stage)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import resource
import shutil
import subprocess
import time

PKG=Path(__file__).resolve().parents[1]
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument('--qcp-home',type=Path,required=True)
ap.add_argument('--run-dir',type=Path,required=True)
ap.add_argument('--jobs',type=int,default=8)
a=ap.parse_args(); qh=a.qcp_home.resolve(); rd=a.run_dir.resolve()
rd.mkdir(parents=True,exist_ok=False)
flags=json.loads((qh/'runtime/coq-flags.json').read_text())['flags']
env=qh/'env-exec.sh'; st={'partial':True,'whole_kernel_verified':False,'commands':[]}
dirs={'VektoRvv':'rvv','NeonLib':'neon','C27':'../spec'}
for ns,d in dirs.items(): (rd/ns).mkdir()
coqflags=[x for ns in dirs for x in ['-Q',str(rd/ns),ns]]
def compile_one(ns,name):
    src=PKG/'spec'/name if ns=='C27' else PKG/'contracts'/dirs[ns]/name
    dst=rd/ns/name;shutil.copyfile(src,dst)
    argv=['timeout','900','prlimit','--as=34359738368','--',str(env),*flags,*coqflags,str(dst)]
    start=time.monotonic();p=subprocess.run(argv,cwd=rd,capture_output=True,text=True)
    (rd/(name+'.log')).write_text(p.stdout+p.stderr)
    st['commands'].append({'argv':argv,'rc':p.returncode,'seconds':time.monotonic()-start,
                           'child_usage':list(resource.getrusage(resource.RUSAGE_CHILDREN))})
    if p.returncode: raise RuntimeError(name)
try:
    layers=[
        [('VektoRvv','RvvModel.v'),('NeonLib','NeonLib.v')],
        [('VektoRvv','RvvNan.v'),('NeonLib','NeonLibFacts.v'),('NeonLib','NeonLibLengths.v')],
        [('C27','Model.v'),('C27','FloatComm.v'),('C27','Tactics.v'),('C27','NeonMemory.v')],
        [('C27','Numeric.v'),('C27','Observation.v'),('C27','CompareMemory.v')],
        [('C27','Memory.v'),('C27','Neon.v')]]
    for layer in layers:
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            list(pool.map(lambda t:compile_one(*t),layer))
    st['base_compiled']=True
finally:
    (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
print('base model compilation completed; whole-kernel proofs remain pending')
raise SystemExit(3)
