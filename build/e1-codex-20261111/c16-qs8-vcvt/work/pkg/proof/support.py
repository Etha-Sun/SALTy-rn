#!/usr/bin/env python3
"""Fresh dependency-ordered support compilation; development --compile uses own source tree."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import subprocess
import sys
import time

PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--compile',nargs='*');a=ap.parse_args();assert a.jobs==32
    rd=a.run_dir.resolve();l=json.loads((PKG/'ledger.json').read_text());root=Path(l['tools']['repo_root']);lib=Path(l['library']['path'])
    if a.compile is None:
        assert not rd.exists() or not any(rd.iterdir()),'fresh run-dir required'
        rd.mkdir(parents=True,exist_ok=True)
        for sub in ['neon','rvv']:(rd/sub).mkdir()
        for f in ['NeonLib.v','NeonLibFacts.v','NeonLibLengths.v']:shutil.copyfile(lib/'neon'/f,rd/'neon'/f)
        shutil.copyfile(lib/'rvv/RvvModel.v',rd/'rvv/RvvModel.v')
        stages=[['neon/NeonLib.v','rvv/RvvModel.v'],['neon/NeonLibFacts.v','neon/NeonLibLengths.v'],
                ['QuantizedModel.v','ByteBridge.v','observation.v','AddressFacts.v'],['CvtModel.v'],
                ['Arithmetic.v'],['NeonArithmetic.v'],['ListFacts.v'],['TailFacts.v']]
    else:stages=[a.compile]
    for f in [PKG/'proof/QuantizedModel.v',*sorted((PKG/'proof/coq').glob('*.v'))]:shutil.copyfile(f,rd/f.name)
    shutil.copyfile(PKG/'spec/observation.v',rd/'observation.v')
    flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
    common=[root/'.local/qcp/env-exec.sh',*flags,'-Q',rd,'','-Q',rd/'neon','NeonLib','-Q',rd/'rvv','VektoRvv']
    st=dict(argv=[sys.executable]+sys.argv,jobs=32,commands=[],passed=False,kernel_proved=False)
    def compile(f):
        f=rd/f;cmd=list(map(str,['timeout','600','prlimit','--as=34359738368',*common,f]));t=time.time()
        r=subprocess.run(cmd,capture_output=True,cwd=rd,timeout=610)
        (rd/(f.stem+'.log')).write_bytes(r.stdout+r.stderr)
        return dict(argv=cmd,rc=r.returncode,seconds=time.time()-t)
    try:
        for stage in stages:
            with ThreadPoolExecutor(max_workers=a.jobs) as pool:results=list(pool.map(compile,stage))
            st['commands']+=results
            assert all(x['rc']==0 for x in results),'compile failed: '+','.join(x['argv'][-1] for x in results if x['rc'])
        st['passed']=True;print('PASS support compilation')
    except Exception as e:st['error']=repr(e);print(repr(e))
    (rd/('status-'+str(time.time_ns())+'.json')).write_text(json.dumps(st,indent=2)+'\n')
    return 0 if st['passed'] else 1

if __name__=='__main__':sys.exit(main())
