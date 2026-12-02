"""Extract actual public callee contracts; compose the two proved kernels."""
from pathlib import Path
import concurrent.futures
import hashlib
import json
import re
import resource
import shutil
import subprocess
import sys
from neon_unit import unit as neon
from rvv_unit import unit as rvv

PKG=Path(__file__).resolve().parents[2]

def declaration(source,name):
    start=source.index('void '+name+'(')
    end=source.index('*/',start)+2
    text=source[start:end]
    assert text.count('/*@ With')==1 and 'Ensure' in text
    return text+';\n'

def make(lib,out,vlen):
    out=Path(out);out.mkdir(parents=True,exist_ok=False)
    na=neon(lib,out/'a').read_text();rb=rvv(lib,out/'b',vlen).read_text()
    struct=re.search(r'struct xnn_qs8_lrelu_params \{.*?\n\};',na,re.S)[0]
    a=declaration(na,'test_neon');b=declaration(rb,'test_rvv')
    prefix=(lib/'neon/neon_types.h').read_text()+'''\n/*@ include strategies "qlr.strategies" */
/*@ Import Coq Require Import Qlr.Model VektoRvv.RvvModel */
/*@ Extern Coq (qlr_values:Z->Z->Z->Z->Z->list Z->list Z)
 (qlr_byte_list:list Z->Prop) (vsl_ok:Z->(Z->Z)->Prop) */
'''+struct+'\n'
    (out/'kernel_contracts.h').write_text(prefix+a+b)
    text=(PKG/'spec.c').read_text().replace('VLMAX',str(vlen//2))
    (out/'unit.c').write_text(text)
    (out/'spec').mkdir();shutil.copyfile(PKG/'spec/compare_outputs.c',out/'spec/compare_outputs.c')
    shutil.copyfile(PKG/'proof/whole/qlr.strategies',out/'qlr.strategies')
    pins={name:hashlib.sha256(text.encode()).hexdigest()for name,text in [('neon_contract',a),('rvv_contract',b)]}
    (out/'callee-contract-pins.json').write_text(json.dumps(pins,indent=2)+'\n')
    return out

def generate(out,ledger,jobs=32):
    out=Path(out).resolve();out.mkdir(parents=True,exist_ok=False)
    lib=Path(ledger['library']['manifest']['path']).parent
    root=Path(ledger['repo_root']);records=[]
    def run(vlen):
        d=make(lib,out/f'spec{vlen}',vlen)
        commands=[('cpp',[ledger['tools']['gcc']['path'],'-E','-P','-CC',d/'unit.c','-o',d/'unit.i']),
          ('qcp',[root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
            '-slp',d,'QlrStrat','--input-file='+str(d/'unit.i'),'--coq-output-dir='+str(d/'coq'),
            '--coq-logic-path=QlrSpec'+str(vlen)])]
        for label,argv in commands:
            argv=list(map(str,argv))
            def limits():resource.setrlimit(resource.RLIMIT_AS,(32*2**30,32*2**30))
            rec=dict(argv=argv,cwd=str(d),rc=None,timeout_seconds=900,memory_limit_bytes=32*2**30);records.append(rec)
            with (d/(label+'.out')).open('w')as so,(d/(label+'.err')).open('w')as se:
                try:
                    p=subprocess.run(argv,cwd=d,stdout=so,stderr=se,timeout=900,preexec_fn=limits);rec['rc']=p.returncode
                except subprocess.TimeoutExpired:
                    rec['rc']=124
                    raise
            assert p.returncode==0,(vlen,label)
    try:
        with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
            for _ in pool.map(run,[128,256,512]):pass
        return dict(passed=True,scope='spec VC generation only')
    finally:(out/'commands.json').write_text(json.dumps(records,indent=2)+'\n')

if __name__=='__main__':
    print(generate(sys.argv[1],json.loads((PKG/'ledger.json').read_text()),32))
