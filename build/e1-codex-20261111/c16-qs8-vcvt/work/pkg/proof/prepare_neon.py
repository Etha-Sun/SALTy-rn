#!/usr/bin/env python3
"""Canonical library types/prototypes + original A -> approved X-C tool."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

PKG=Path(__file__).resolve().parents[1]

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=Path,required=True)
    a=ap.parse_args();rd=a.run_dir.resolve()
    if rd.exists() and any(rd.iterdir()):ap.error('run-dir must be empty')
    rd.mkdir(parents=True,exist_ok=True)
    l=json.loads((PKG/'ledger.json').read_text());root=Path(l['tools']['repo_root']);lib=Path(l['library']['path'])
    src=PKG/'impl/qs8-vcvt.A-neon.c'
    clean=re.sub(r'/\*.*?\*/|//[^\n]*','',src.read_text(),flags=re.S)
    wanted=set(re.findall(r'\b(v\w+)\s*\(',clean))
    types=(lib/'neon/neon_types.h').read_text();vtypes=set(re.findall(r'typedef struct (\w+)',types))
    canon=re.sub(r'/\*.*?\*/','',(lib/'neon/neon_contracts.h').read_text(),flags=re.S)
    protos=[];found=set()
    for result,name,args in re.findall(r'\b(void|float|int|unsigned int)\s+qcpo_(\w+)\(([^;]*?)\)\s*;',canon):
        if name not in wanted or name in found:continue
        aa=[x.strip() for x in args.split(',')];ret=result
        m=re.fullmatch(r'(\w+)\s*\*qcp_r',aa[0])
        if m and m[1] in vtypes:ret=m[1];aa=aa[1:]
        for i,x in enumerate(aa):
            v=re.fullmatch(r'(?:const\s+)?(\w+)\s*\*(\w+)',x)
            if v and v[1] in vtypes:aa[i]=v[1]+' '+v[2]
        protos.append(ret+' '+name+'('+', '.join(aa)+');');found.add(name)
    assert wanted==found,(wanted-found,found-wanted)
    micro=(root/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    start=micro.index('struct xnn_qs8_cvt_params {');end=micro.index('\n};',start)+3
    pre='''#define NULL 0
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
'''
    (rd/'unit.c').write_text(pre+types+'\n'+micro[start:end]+'\n'+'\n'.join(protos)+'\n#include "'+str(src)+'"\n')
    commands=[['gcc','-E','-P','-CC','-nostdinc',rd/'unit.c','-o',rd/'unit.i'],
              [sys.executable,PKG/'tools/rvv_ptr_lower/rvv_ptr_lower.py',rd/'unit.i','--isa','neon','--preprocessed',
               '--config',PKG/'tools/rvv_ptr_lower/config-neon-xc.json','--entry','test_neon','--out-dir',rd/'lowered']]
    st=dict(argv=[sys.executable]+sys.argv,scope='unchanged A X-C preparation only',passed=False,kernel_proved=False,commands=[])
    try:
        for i,cmd in enumerate(commands):
            cmd=list(map(str,cmd));r=subprocess.run(cmd,capture_output=True,timeout=180,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(root)))
            (rd/f'command{i}.log').write_bytes(r.stdout+r.stderr)
            st['commands'].append(dict(argv=cmd,rc=r.returncode))
            assert r.returncode==0,r.stderr[-2000:].decode(errors='replace')
        output=rd/'lowered/unit.normalized.c'
        st['output_sha256']=hashlib.sha256(output.read_bytes()).hexdigest()
        st['passed']=True
        print('PASS: original A through canonical prototype prelude and approved X-C')
    except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr)
    finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
    return 0 if st['passed'] else 1

if __name__=='__main__':sys.exit(main())
