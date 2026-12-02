#!/usr/bin/env python3
"""Prepare NEON X-C using canonical library types and declaration-only prototypes.
No intrinsic contracts are defined here. Ordinary math helpers are verbatim extracts.
"""
import argparse, hashlib, json, os, pathlib, re, subprocess, sys
P=pathlib.Path(__file__).resolve().parents[1]
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args()
    rd=a.run_dir.resolve();rd.mkdir(parents=True)
    l=json.loads((P/'ledger.json').read_text());root=pathlib.Path(l['tools']['repo_root']);lib=pathlib.Path(l['library']['path'])
    canon=(lib/'neon/neon_contracts.h').read_text();canon=re.sub(r'/\*.*?\*/','',canon,flags=re.S)
    src=P/'impl/qd8-f32-qc4w-gemm-minmax.A-neon.c'
    clean=re.sub(r'/\*.*?\*/|//[^\n]*','',src.read_text(),flags=re.S)
    wanted=set(re.findall(r'\b(v\w+)\s*\(',clean));types=(lib/'neon/neon_types.h').read_text()
    vector_types=set(re.findall(r'typedef struct (\w+)',types));protos=[];found=set()
    for result,name,args in re.findall(r'\b(void|float|int|unsigned int)\s+qcpo_(\w+)\(([^;]*?)\)\s*;',canon):
        if name not in wanted:continue
        aa=[x.strip() for x in args.split(',')];ret=result
        m=re.fullmatch(r'(\w+)\s*\*qcp_r',aa[0])
        if m and m[1] in vector_types:ret=m[1];aa=aa[1:]
        for i,x in enumerate(aa):
            v=re.fullmatch(r'(?:const\s+)?(\w+)\s*\*(\w+)',x)
            if v and v[1] in vector_types:aa[i]=v[1]+' '+v[2]
        protos.append(ret+' '+name+'('+', '.join(aa)+');');found.add(name)
    assert found==wanted,(wanted-found,found-wanted)
    # Minimal type/macros prelude, no numerical operation implementation.
    pre='''typedef unsigned long long size_t;
typedef unsigned long long uintptr_t;
typedef signed char int8_t;
typedef unsigned char uint8_t;
typedef short int16_t;
typedef unsigned short uint16_t;
typedef int int32_t;
typedef unsigned int uint32_t;
typedef long long int64_t;
typedef unsigned long long uint64_t;
typedef _Bool bool;
#define NULL 0
#define INT8_C(x) x
#define XNN_OOB_READS
#define XNN_ARCH_ARM64 1
#define XNN_LIKELY(x) (x)
#define XNN_UNLIKELY(x) (x)
#define XNN_INLINE inline
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
'''
    micro=(root/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    for name in ['xnn_f32_qc4w_minmax_params','xnn_qd8_quantization_params']:
        start=micro.index('struct '+name+' {');end=micro.index('\n};',start)+3;pre+=micro[start:end]+'\n'
    math=(root/'benchmark/XNNPACK/src/xnnpack/math.h').read_text()
    start=math.index('XNN_INLINE static bool is_po2(');end=math.index('XNN_INLINE static size_t mod_po2(',start)
    pre+=math[start:end]
    unit=pre+'\n'+types+'\n'+'\n'.join(protos)+'\n#include "'+str(src)+'"\n'
    (rd/'unit.c').write_text(unit)
    cmds=[['gcc','-E','-P','-CC','-nostdinc',rd/'unit.c','-o',rd/'unit.i'],
          [sys.executable,P/'tools/rvv_ptr_lower/rvv_ptr_lower.py',rd/'unit.i','--isa','neon','--preprocessed',
           '--config',P/'tools/rvv_ptr_lower/config-neon-xc.json','--entry','test_neon','--out-dir',rd/'lowered']]
    st=dict(argv=[sys.executable]+sys.argv,scope='NEON X-C preparation, no kernel proof',commands=[],passed=False,
            inputs={str(f):hashlib.sha256(f.read_bytes()).hexdigest() for f in [src,lib/'neon/neon_types.h',lib/'neon/neon_contracts.h',root/'benchmark/XNNPACK/src/xnnpack/math.h',root/'benchmark/XNNPACK/src/xnnpack/microparams.h']})
    try:
        for i,cmd in enumerate(cmds):
            r=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=180,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(root)))
            (rd/('command%d.log'%i)).write_bytes(r.stdout+r.stderr);st['commands'].append(dict(argv=list(map(str,cmd)),rc=r.returncode))
            assert r.returncode==0,r.stderr[-2000:].decode(errors='replace')
        st['passed']=True;print('PASS NEON preprocessing/X-C; original implementation included verbatim')
    finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
if __name__=='__main__':main()
