#!/usr/bin/env python3
"""Compile fresh copies of the shared models and the lane bridge."""
import concurrent.futures
import json
from pathlib import Path
import resource
import shutil
import subprocess

PKG=Path(__file__).resolve().parents[1]


def build_lane(out, ledger, jobs=32):
    out=Path(out).resolve()
    out.mkdir(parents=True,exist_ok=False)
    root=Path(ledger['repo_root'])
    lib=Path(ledger['library']['manifest']['path']).parent
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    for sub in ('neon','rvv'):
        (out/sub).mkdir()
    shutil.copy2(lib/'neon/NeonLib.v',out/'neon/NeonLib.v')
    shutil.copy2(lib/'rvv/RvvModel.v',out/'rvv/RvvModel.v')
    shutil.copy2(PKG/'proof/LaneBridge.v',out/'LaneBridge.v')
    common=[str(root/'.local/qcp/env-exec.sh')]+flags+[
        '-Q',str(out/'neon'),'NeonLib','-Q',str(out/'rvv'),'VektoRvv']
    records=[]
    def run(file):
        def limits():
            resource.setrlimit(resource.RLIMIT_AS,(32*2**30,32*2**30))
        argv=common+[str(out/file)]
        r=subprocess.run(argv,cwd=out,capture_output=True,text=True,timeout=600,preexec_fn=limits)
        (out/(Path(file).stem+'.log')).write_text(r.stdout+r.stderr)
        records.append({'argv':argv,'cwd':str(out),'rc':r.returncode})
        if r.returncode:
            raise RuntimeError(f'{file} coqc failed; see {out}')
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            fs=[pool.submit(run,file) for file in ('neon/NeonLib.v','rvv/RvvModel.v')]
            for f in fs: f.result()
        run('LaneBridge.v')
        txt=(out/'LaneBridge.log').read_text()
        assert txt.count('Closed under the global context')==5, txt
        return {'passed':True,'scope':'lane bridge and concrete model counterexamples only',
                'assumptions':'Closed under the global context (five checks)'}
    finally:
        (out/'commands.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    import sys
    print(build_lane(sys.argv[1],json.loads((PKG/'ledger.json').read_text()),32))
