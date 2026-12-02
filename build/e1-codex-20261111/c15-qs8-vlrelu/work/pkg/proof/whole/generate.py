"""Generate complete annotated kernel VCs from lowering outputs."""
from pathlib import Path
import concurrent.futures
import json
import resource
import shutil
import subprocess
import sys
import time
from neon_unit import unit as neon
from rvv_unit import unit as rvv


def generate(pkg, out, ledger, jobs=32):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=False)
    lib=Path(ledger['library']['manifest']['path']).parent
    root=Path(ledger['repo_root']);records=[]
    def execute(name,argv,cwd,limit=180):
        start=time.time()
        def limits():resource.setrlimit(resource.RLIMIT_AS,(32*2**30,32*2**30))
        rec=dict(name=name,argv=list(map(str,argv)),cwd=str(cwd),rc=None,timeout_seconds=limit,memory_limit_bytes=32*2**30);records.append(rec)
        with (out/(name+'.out')).open('w')as so,(out/(name+'.err')).open('w')as se:
            try:
                r=subprocess.run(list(map(str,argv)),cwd=cwd,stdout=so,stderr=se,timeout=limit,preexec_fn=limits)
                rec['rc']=r.returncode
            except subprocess.TimeoutExpired:
                rec['rc']=124
                raise
            finally:rec['seconds']=time.time()-start
        assert r.returncode==0,name
    try:
        for profile in ['neon','rvv128','rvv256','rvv512']:
            d=out/profile
            if profile=='neon': neon(lib,d)
            else: rvv(lib,d,int(profile[3:]))
            shutil.copyfile(Path(pkg)/'proof/whole/qlr.strategies',d/'qlr.strategies')
            execute(profile+'-cpp',[ledger['tools']['gcc']['path'],'-E','-P','-CC',
                '-I'+str(lib/'neon'),d/'unit.c','-o',d/'unit.i'],d)
        def run(profile):
            d=out/profile;ns='QlrNeon'if profile=='neon'else'QlrRvv'+profile[3:]
            execute(profile+'-qcp',[str(root/'.local/qcp/env-exec.sh'),'qcp',
                '--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
                '-slp',str(d),'QlrStrat','--input-file='+str(d/'unit.i'),
                '--coq-output-dir='+str(d/'coq'),'--coq-logic-path='+ns],d,900)
            assert 'Successfully finished symbolic execution' in (out/(profile+'-qcp.out')).read_text()
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
            fs=[pool.submit(run,p)for p in ['neon','rvv128','rvv256','rvv512']]
            for f in fs:f.result()
        return dict(passed=True,scope='VC generation only, not checked proofs')
    finally:
        (out/'commands.json').write_text(json.dumps(records,indent=2)+'\n')


if __name__=='__main__':
    pkg=Path(__file__).resolve().parents[2]
    print(generate(pkg,sys.argv[1],json.loads((pkg/'ledger.json').read_text()),32))
