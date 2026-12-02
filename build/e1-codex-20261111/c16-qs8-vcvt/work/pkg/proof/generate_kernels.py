#!/usr/bin/env python3
"""Insert only contracts/invariants/where comments into approved tool output."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys

PKG=Path(__file__).resolve().parents[1]
LEDGER=json.loads((PKG/'ledger.json').read_text())
ROOT=Path(LEDGER['tools']['repo_root'])
LIB=Path(LEDGER['library']['path'])

def params(p='params'):
    return ' * '.join('store(&('+p+'->scalar.'+f+'), '+t+', '+v+')' for f,t,v in [
        ('input_zero_point','short','izp'),('multiplier','int','m'),('output_zero_point','short','ozp')])

def pure():
    return ('0 < batch@pre && batch@pre <= (2*9223372036854775807-6) && '
            '0 < input@pre && input@pre + batch@pre + 7 <= (2*9223372036854775807+2) && '
            '0 < output@pre && output@pre + batch@pre <= (2*9223372036854775807+1) && '
            'params == params@pre && cvt_domain(izp,m,ozp) && -128<=izp && izp<=127 && 1<=m && m<=32768 && -128<=ozp && ozp<=127 && cvt_input(A) && '
            'sizeof(int8_t)==1 && batch % sizeof(int8_t)==0 && '
            'Zlength(A) == batch@pre+7 && vsl_ok(64,vf128) && vsl_ok(128,vf256) && vsl_ok(256,vf512)')

def heap(k,remain):
    return ('CharArray::full(input@pre,batch@pre+7,A) * '
            'CharArray::full(output@pre,'+k+',cvt_values(izp,m,ozp,sublist(0,'+k+',A))) * '
            'CharArray::undef_full(output,'+remain+') * '+params())

def contract():
    return '''/*@ With (A : list Z) (izp : Z) (m : Z) (ozp : Z)
    (vf128 : Z -> Z) (vf256 : Z -> Z) (vf512 : Z -> Z)
Require 0 < batch && batch <= (2*9223372036854775807-6) && batch % sizeof(int8_t)==0 && sizeof(int8_t)==1 && input != 0 && output != 0 && params != 0 &&
    0 < input && input+batch+7 <= (2*9223372036854775807+2) &&
    0 < output && output+batch <= (2*9223372036854775807+1) &&
    cvt_domain(izp,m,ozp) && -128<=izp && izp<=127 && 1<=m && m<=32768 && -128<=ozp && ozp<=127 && cvt_input(A) && Zlength(A)==batch+7 &&
    vsl_ok(64,vf128) && vsl_ok(128,vf256) && vsl_ok(256,vf512) &&
    CharArray::full(input,batch+7,A) * CharArray::undef_full(output,batch) * PARAMS
Ensure CharArray::full(input@pre,batch@pre+7,A) *
    CharArray::full(output@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * PARAMS */'''.replace('PARAMS',params())

def imports():
    return '''/*@ Import Coq Require Import CvtModel VektoRvv.RvvModel */
/*@ Extern Coq (cvt_values : Z -> Z -> Z -> list Z -> list Z)
 (cvt_domain : Z -> Z -> Z -> Prop) (cvt_input : list Z -> Prop)
 (vsl_ok : Z -> (Z -> Z) -> Prop) */
'''

def toks(s):
    return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',s,flags=re.S))

def frontend(side,v,archive=False):
    micro=(ROOT/'benchmark/XNNPACK/src/xnnpack/microparams.h').read_text()
    start=micro.index('struct xnn_qs8_cvt_params {');end=micro.index('\n};',start)+3
    hdr='''#define NULL 0
#define XNN_OOB_READS
#define __RISCV_VXRM_RNU 0
#define __RISCV_VXRM_RDN 2
typedef short int16_t;
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
'''
    if side=='rvv':hdr=hdr.replace('void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;\n','')
    hdr+='#include "'+str(LIB/('neon/neon_contracts.h' if side=='neon' else f'rvv/rvv_contracts_vlen{v}.h'))+'"\n'
    hdr+=micro[start:end]+'\n'+imports()
    hdr+='#include "'+str(PKG/'proof/strategies/qs8_array_def.h')+'"\n'
    hdr+='/*@ include strategies "'+str(PKG/'proof/strategies/qs8_array.strategies')+'" */\n'
    if archive:
        hdr=hdr.replace(str(LIB)+'/','').replace(str(PKG)+'/','')
    return hdr

def neon(src):
    fn=src[src.index('void test_neon('):]
    original=fn
    fn=fn.replace('{',contract()+'\n{',1)
    regs=' * '.join('UShortArray::full('+r+'.s,8,n_vdupq_n_s16('+val+'))' for r,val in [
        ('vinput_zero_point','izp'),('vmultiplier','-m'),('voutput_zero_point','ozp')])
    common=pure()+' && 0 <= batch && batch <= batch@pre && k==batch@pre-batch && input==input@pre+k && output==output@pre+k'
    invariant='/*@ Inv Assert exists (k:Z), '+common+' && '+heap('k','batch')+' * '+regs+' */\n'
    anchor='  for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t)) {'
    assert fn.count(anchor)==1
    fn=fn.replace(anchor,invariant+anchor)
    # Read-only original window, explicit canonical memory witnesses.
    fn=re.sub(r'(qcpo_vld1_s8\([^;]+\))',r'\1 /*@ where base=input@pre, n=batch@pre+7, idx=batch@pre-batch, L=A */',fn)
    # Make the byte-count partition available to the symbolic executor.
    tail='''/*@ Assert exists (k:Z) (b4:Z) (b2:Z) (b1:Z), COMMON &&
      1 <= batch && batch <= 7 && b4==(batch & 4) && b2==(batch & 2) && b1==(batch & 1) &&
      (b4==0 || b4==4) && (b2==0 || b2==2) && (b1==0 || b1==1) && batch==b4+b2+b1 &&
      HEAP * REGS */
'''.replace('COMMON',common).replace('HEAP',heap('k','batch')).replace('REGS',regs)
    fn=fn.replace('    qcp_assert(batch >= 1 * sizeof(int8_t));',tail+'    qcp_assert(batch >= 1 * sizeof(int8_t));',1)
    assert toks(original)==toks(fn)
    return fn

def rvv(src,v):
    cap=v//2;vf=f'vf{v}'
    fn=src[src.index('void test_rvv('):];original=fn
    fn=fn.replace('{',contract()+'\n{',1)
    common=(pure()+' && batch==batch@pre && input_zero_point==izp && negative_multiplier==-m && output_zero_point==ozp && '
            'input_end==input@pre+batch@pre && output==output@pre+k && input==input@pre+k+vl && '
            '0<=k && k<batch@pre && 0<vl && vl<='+str(cap)+' && k+vl<=batch@pre')
    inv='/*@ Inv Assert exists (k:Z) (T:list Z), '+common+' && Zlength(T)=='+str(cap)+'-vl && '+heap('k','batch@pre-k')+' * UCharArray::full(vx.s,'+str(cap)+',app(rv_vle_s8_list(vl,sublist(k,k+vl,A)),T)) */\n'
    fn=fn.replace('    while (input < input_end) {',inv+'    while (input < input_end) {',1)
    fn=re.sub(r'(__riscv_vsetvl_e8m4\([^;]+\))',r'\1 /*@ where vf='+vf+' */',fn)
    fn=re.sub(r'(qcp_p_vle8_v_i8m4\(&vx, input, vl\))',r'\1 /*@ where b=input@pre, n=batch@pre+7, L=A */',fn)
    assert toks(fn)==toks(original)
    return fn

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--side',choices=['neon','rvv'],required=True)
    ap.add_argument('--lowered',type=Path,required=True);ap.add_argument('--vlen',type=int,default=128)
    ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args()
    rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
    fn=neon(a.lowered.read_text()) if a.side=='neon' else rvv(a.lowered.read_text(),a.vlen)
    (rd/'unit.c').write_text(frontend(a.side,a.vlen)+fn)
    cpp=['gcc','-E','-P','-CC','-nostdinc',str(rd/'unit.c'),'-o',str(rd/'flat.c')]
    subprocess.run(cpp,check=True)
    (rd/'qcp').mkdir(exist_ok=True)
    cmd=['timeout','900','prlimit','--as=103079215104',str(ROOT/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
         '--input-file='+str(rd/'flat.c'),'--coq-output-dir='+str(rd/'qcp'),'--coq-logic-path=Cvt'+a.side+str(a.vlen),
         '-slp',str(PKG/'proof/strategies'),'qs8_array']
    r=subprocess.run(cmd,capture_output=True,timeout=930)
    (rd/'qcp.log').write_bytes(r.stdout+r.stderr)
    (rd/'status.json').write_text(json.dumps(dict(argv=[sys.executable]+sys.argv,commands=[dict(argv=cpp,rc=0),dict(argv=cmd,rc=r.returncode)],command=cmd,rc=r.returncode,kernel_proved=False),indent=2)+'\n')
    print('QCP',a.side,a.vlen,'rc',r.returncode);print((r.stdout+r.stderr).decode(errors='replace')[-2500:])
    return r.returncode

if __name__=='__main__':sys.exit(main())
