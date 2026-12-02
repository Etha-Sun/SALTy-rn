#!/usr/bin/env python3
"""Rebuild an approved NEON QCP unit in a fresh run directory.
Development generation/type-checking is partial and never returns package rc=0.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--jobs',required=True,type=int)
    ap.add_argument('--run-dir',required=True,type=Path)
    a=ap.parse_args();assert a.jobs==32
    d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir())
    d.mkdir(parents=True,exist_ok=True);root=toolchain_root()
    status=dict(command=sys.argv,jobs=a.jobs,scope='NEON symbolic execution, not full kernel proof',steps=[],rc=1)
    def run(cmd,tag,timeout=1200):
        cmd=['prlimit','--as=34359738368','--','timeout',str(timeout),*map(str,cmd)]
        t=time.monotonic();p=subprocess.run(cmd,cwd=PKG,capture_output=True,text=True)
        (d/(tag+'.log')).write_text(p.stdout+p.stderr)
        status['steps'].append(dict(command=cmd,rc=p.returncode,seconds=round(time.monotonic()-t,3)))
        (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
        if p.returncode:raise RuntimeError(tag+' failed: '+(p.stdout+p.stderr)[-900:])
    try:
        patch=PKG/'manual-rewrites/01-neon-bh-selfassign.patch'
        assert hashlib.sha256(patch.read_bytes()).hexdigest()=='db032f9ae52b258955176025be7f062c31f2472ef6b094b746482ff790c5eca2'
        before=PKG/'proof/lowered/neon/x32-transposec.A-neon.normalized.c'
        patched=d/'neon.patched.c';patched.write_bytes(before.read_bytes())
        run(['patch','--fuzz=0',str(patched),str(patch)],'apply_patch')
        assert patched.read_text().replace('    bh = bh;\n','',1)==before.read_text()
        run([sys.executable,PKG/'proof/gen/neon.py',d/'neon.c',patched],'generate')
        run(['gcc','-E','-P','-CC','-nostdinc','-I'+str(PKG/'contracts/unified/neon'),d/'neon.c','-o',d/'neon.i'],'cpp')
        run([root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
             '--input-file='+str(d/'neon.i'),'--coq-output-dir='+str(d/'qcp'),'--coq-logic-path=Neon'],'qcp')
        run([sys.executable,PKG/'proof/lib/scan_goal.py',d/'qcp/neon_goal.v'],'b1')
        status['rc']=3
    except Exception as e:
        status['error']=str(e)
    (d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
    print(json.dumps(dict(rc=status['rc'],steps=[s['rc'] for s in status['steps']],error=status.get('error'))))
    return status['rc']
if __name__=='__main__':raise SystemExit(main())
