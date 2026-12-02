#!/usr/bin/env python3
"""Compile released models and local arithmetic lemmas fresh (not C-body proofs)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args();assert a.jobs==32
    rd=a.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):ap.error('run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    l=json.loads((PKG/'ledger.json').read_text());root=Path(l['tools']['repo_root']);lib=Path(l['library']['path'])
    nd=rd/'neon';vd=rd/'rvv';nd.mkdir();vd.mkdir()
    for f in ['NeonLib.v','NeonLibFacts.v']:shutil.copyfile(lib/'neon'/f,nd/f)
    shutil.copyfile(lib/'rvv/RvvModel.v',vd/'RvvModel.v')
    shutil.copyfile(PKG/'proof/QuantizedModel.v',rd/'QuantizedModel.v')
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    common=[root/'.local/qcp/env-exec.sh',*flags,'-Q',nd,'NeonLib','-Q',vd,'VektoRvv']
    st=dict(argv=[sys.executable]+sys.argv,jobs=32,passed=False,kernel_proved=False,commands=[])
    def compile(path):
        cmd=list(map(str,['timeout','600','prlimit','--as=34359738368',*common,path]));t=time.time()
        r=subprocess.run(cmd,capture_output=True,cwd=rd,timeout=610)
        log=path.stem+'.log';(rd/log).write_bytes(r.stdout+r.stderr)
        result=dict(argv=cmd,rc=r.returncode,seconds=time.time()-t,log=log)
        return result
    try:
        with ThreadPoolExecutor(max_workers=a.jobs) as pool:
            first=list(pool.map(compile,[nd/'NeonLib.v',vd/'RvvModel.v']))
        st['commands']+=first
        assert all(c['rc']==0 for c in first), 'released model compilation failed'
        for p in [nd/'NeonLibFacts.v',rd/'QuantizedModel.v']:
            result=compile(p);st['commands'].append(result)
            assert result['rc']==0,p.name+' failed'
        out=(rd/'QuantizedModel.log').read_text()
        assert out.count('Closed under the global context')==6, 'unexpected assumptions in arithmetic evidence'
        st['passed']=True
        print('PASS: 6 closed arithmetic lemmas, fresh released model compilation')
    except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr)
    finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    return 0 if st['passed'] else 1

if __name__=='__main__':sys.exit(main())
