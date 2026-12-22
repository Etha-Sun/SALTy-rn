#!/usr/bin/env python3
"""Unsigned64 RVV stride interface: symbolic QCP goals, LP64 compile assertions, closed Coq facts.
No large unsigned stride is executed or used to allocate a buffer here.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
sys.path.insert(0, str(Path(__file__).resolve().parent))
from stride_abi_check import OPS, equality_term

HERE=Path(__file__).resolve().parent
WORK=HERE.parent.parent
REPO=Path('/srv/home/yuechunsun/tools/lean')
ENV=REPO/'.local/qcp/env-exec.sh'
VALUES=(0,2147483648,4294967296,9223372036854775807,9223372036854775808,
        18446744069414584320,18446744073709551612,18446744073709551615)


def probe(header,aliases,vlen,op,nf,alias):
    N=vlen//16
    ty='vuint32m2_t' if nf==1 else 'vuint32m2x%d_t'%nf
    text=header+'\n'+(aliases if alias else '')+'\n'
    for i,u in enumerate(VALUES):
        expr='rv_ustrided_tuple(%d, %d, 2, (size_t)in@pre - b, stride@pre, L, nil)'%(nf,N)
        if nf!=1:expr='rv_vget_list(%d, %d, %s)'%(N,nf-1,expr)
        store='qcp_p_vse32_v_u32m2(out, &result, 2);' if nf==1 else 'vuint32m2_t c; qcp_p_vget_v_u32m2x%d_u32m2(&c, &result, %d); qcp_p_vse32_v_u32m2(out, &c, 2);'%(nf,nf-1)
        text+='''
void ustride_%d(const uint32_t *in, uint32_t *out, size_t stride)
/*@ With (b : Z) (n : Z) (L : list Z)
    Require stride == %d && b <= (size_t)in &&
      (size_t)in + rv_stride_width(%d, 2) <= b+4*n &&
      b <= (size_t)in + rv_stride_last(2, rv_decode_ustride(stride)) &&
      (size_t)in + rv_stride_last(2, rv_decode_ustride(stride)) + rv_stride_width(%d, 2) <= b+4*n &&
      UIntArray::full(b,n,L) * UIntArray::undef_full(out,2)
    Ensure UIntArray::full(b,n,L) * UIntArray::full(out@pre,2,rv_vse_u32_list(2,%s)) */
{
  %s result;
  %s(&result, in, stride, 2) /*@ where b=b, n=n, L=L */;
  %s
}
'''%(i,u,nf,nf,expr,ty,op if alias else op+'_ustride',store)
    return text


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--lib-dir',type=Path,required=True)
    ap.add_argument('--run-dir',type=Path,required=True)
    ap.add_argument('--jobs',type=int,required=True)
    a=ap.parse_args();assert a.jobs==32
    lib=a.lib_dir.resolve();d=a.run_dir.resolve()
    assert not d.exists() or not any(d.iterdir()),'run directory must be empty'
    d.mkdir(parents=True,exist_ok=True)
    t0=time.monotonic()
    st=dict(command_line=[sys.executable]+sys.argv,rc=1,jobs=a.jobs,scope='symbolic unsigned64 stride ABI; no large-memory execution',steps=[],checks={})
    def save():(d/'status.json').write_text(json.dumps(st,indent=1)+'\n')
    save()
    env=dict(os.environ,ZIG_LOCAL_CACHE_DIR=str(d/'zig-cache'),ZIG_GLOBAL_CACHE_DIR=str(d/'zig-global'))
    def run(tag,cmd,output=None):
        command=['prlimit','--as=17179869184','--','timeout','600',*map(str,cmd)]
        t=time.monotonic();r=subprocess.run(command,cwd=d,env=env,capture_output=True,text=True)
        if output is not None:output.write_text(r.stdout)
        (d/(tag+'.log')).write_text(r.stderr if output is not None else r.stdout+r.stderr)
        return dict(tag=tag,command_line=command,rc=r.returncode,seconds=round(time.monotonic()-t,3))
    flags=['--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info']
    alias_header=(HERE/'rvv_ustride_aliases.h').read_text()
    tasks=[]
    for v in (128,256,512):
        header=(lib/f'rvv_contracts_vlen{v}.h').read_text()
        for op,nf in OPS:
            for alias in (False,True):
                tag='v%d_nf%d_%s'%(v,nf,'alias' if alias else 'direct')
                src=d/(tag+'.c');src.write_text(probe(header,alias_header,v,op,nf,alias))
                tasks.append((tag,src,alias))
    def qcp_task(task):
        tag,src,alias=task;steps=[]
        if alias:
            pp=d/(tag+'.pp.c')
            result=run(tag+'_cpp',[shutil.which('cpp'),'-P','-CC',src],pp);steps.append(result)
            if result['rc']!=0:return steps
            src=pp
        result=run(tag,[ENV,'qcp',*flags,'--input-file='+str(src),'--coq-output-dir='+str(d/tag),'--coq-logic-path=UStride'+tag]);steps.append(result)
        return steps
    with ThreadPoolExecutor(a.jobs) as pool:
        st['steps']=[r for group in pool.map(qcp_task,tasks) for r in group]
    checks=st['checks'];checks['qcp_and_preprocessing_succeeded']=all(r['rc']==0 for r in st['steps'])
    facts=[]
    for tag,src,alias in tasks:
        file=d/tag/(tag+('.pp' if alias else '')+'_goal.v')
        goal=file.read_text() if file.exists() else ''
        _,v,nf=tag, int(tag.split('_')[0][1:]),int(tag.split('_')[1][2:])
        pattern=r'\(rv_ustrided_tuple\s+\(%d\)\s+\(%d\)\s+\(2\)\s+\(.*?\)\s+\(stride_pre\)'%(nf,v//16)
        good=bool(goal and '# UInt64' in goal and 'signed_last_nbits' not in goal and 'rv_decode_ustride' in goal)
        for i,u in enumerate(VALUES):
            marker='Function ustride_%d'%i
            if marker not in goal:good=False;continue
            block=goal.split(marker)[1].split('(*----- Function')[0]
            good=good and bool(re.search(pattern,block))
            term=equality_term(block)
            name='literal_'+tag+'_'+str(i)
            facts.append(f'Lemma {name} : {term} = {u}. Proof. reflexivity. Qed.\nPrint Assumptions {name}.\n')
        checks[tag]=good
    # Verify compiler's actual implementation-defined unsigned64 -> ptrdiff_t conversion.
    native=d/'native.c'
    native.write_text('#include <stddef.h>\n#include <stdint.h>\n_Static_assert(sizeof(ptrdiff_t)==8 && sizeof(long)==8,"LP64");\n'+
        ''.join('_Static_assert((ptrdiff_t)%dULL == %s,"unsigned stride conversion");\n'%(u,str(u if u<2**63 else u-2**64)+'LL' if u!=2**63 else '(-9223372036854775807LL-1)') for u in VALUES))
    result=run('native',[REPO/'research/sol-pipeline-comparison-20261030/tools/ziglang/zig','cc','-target','riscv64-linux-musl','-c',native,'-o',d/'native.o']);st['steps'].append(result)
    checks['native_lp64_conversions']=result['rc']==0
    # Compile boundary decoding plus the numeric literals actually observed in all QCP goals.
    local=d/'lib';local.mkdir();shutil.copyfile(lib/'RvvModel.v',local/'RvvModel.v')
    result=run('model',['python3','-I',WORK/'tools/coqc.py','-Q',local,'VektoRvv',local/'RvvModel.v']);st['steps'].append(result)
    checks['coq_model']=result['rc']==0
    proof=d/'UStrideFacts.v'
    expected=[u if u<2**63 else u-2**64 for u in VALUES]
    proof.write_text('''From Coq Require Import ZArith List Bool.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Definition cases : list (Z*Z) := [%s].
Lemma unsigned_decoding : forallb (fun p => rv_decode_ustride (fst p) =? snd p) cases = true.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions unsigned_decoding.
'''%'; '.join('(%d,%d)'%(u,s) for u,s in zip(VALUES,expected))+''.join(facts))
    result=run('coq_facts',['python3','-I',WORK/'tools/coqc.py','-Q',local,'VektoRvv',proof]);st['steps'].append(result)
    text=(d/'coq_facts.log').read_text()
    checks['coq_facts_closed']=result['rc']==0 and text.count('Closed under the global context')==1+len(facts) and 'Axioms:' not in text
    # An erased decode must change the observed signed result at the sign boundary.
    negative=d/'UStrideNoDecode.v'
    negative.write_text('From Coq Require Import ZArith.\nFrom VektoRvv Require Import RvvModel.\nLocal Open Scope Z_scope.\nLemma bad : rv_decode_ustride 18446744073709551615 = 18446744073709551615.\nProof. vm_compute. reflexivity. Qed.\n')
    result=run('negative_decode',['python3','-I',WORK/'tools/coqc.py','-Q',local,'VektoRvv',negative]);st['steps'].append(result)
    checks['decode_negative_control']=result['rc']!=0 and 'Unable to unify' in (d/'negative_decode.log').read_text()
    st['sha256']={str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in [Path(__file__),HERE/'rvv_ustride_aliases.h',*lib.glob('rvv_contracts_vlen*.h'),*d.glob('*.c'),*d.glob('*.v'),*d.glob('*/*_goal.v')]}
    st['cpp']=dict(path=shutil.which('cpp'),sha256=hashlib.sha256(Path(shutil.which('cpp')).read_bytes()).hexdigest())
    st['facts']=1+len(facts);st['symbolic_cases']=len(tasks)*len(VALUES)
    st['rc']=0 if all(checks.values()) else 1;st['seconds']=round(time.monotonic()-t0,3);save()
    print(json.dumps(dict(rc=st['rc'],checks=checks,symbolic_cases=st['symbolic_cases'],facts=st['facts'],seconds=st['seconds'])))
    return st['rc']


if __name__=='__main__':sys.exit(main())
