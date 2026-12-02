#!/usr/bin/env python3
"""Materialize identical function contracts and QCP caller/comparator units."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
from generate_kernels import PKG,ROOT,LIB,contract,frontend,params

def generated_bridge():
    head=frontend('neon',128,archive=True)
    head+='''/*@ Import Coq Require Import observation */
/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */
'''
    for path,name in [(PKG/'proof/lowered/neon/unit.normalized.c','test_neon'),
                      (PKG/'proof/lowered/rvv/qs8-vcvt.Bopt_fixed-rvv.lowered.c','test_rvv')]:
        s=path.read_text();fn=s[s.index('void '+name+'('):];sig=fn[:fn.index('{')].strip()
        head+=sig+'\n'+contract()+';\n'
    compare=(PKG/'proof/bridge/compare.c').read_text()
    head+=compare[:compare.index('{')].strip()+';\n'
    return head

def runtime_bridge(archived):
    # Bind only include locations in the run directory; the archived declaration
    # text remains location independent, and its contracts are compared below.
    for relative,absolute in [
        ('neon/neon_contracts.h',LIB/'neon/neon_contracts.h'),
        ('proof/strategies/qs8_array_def.h',PKG/'proof/strategies/qs8_array_def.h'),
        ('proof/strategies/qs8_array.strategies',PKG/'proof/strategies/qs8_array.strategies')]:
        assert archived.count('"'+relative+'"')==1
        archived=archived.replace('"'+relative+'"','"'+str(absolute)+'"')
    return archived

def generated_spec():
    c=contract().replace('Require ','Require outputs_related(cvt_values(izp,m,ozp,sublist(0,batch,A)),cvt_values(izp,m,ozp,sublist(0,batch,A))) && ',1)
    # The caller owns two disjoint output buffers. [VEKTO-C-018]
    c=c.replace('input != 0 && output != 0 && params != 0', 'input != 0 && output_a != 0 && output_b != 0 && params != 0')
    c=c.replace('0 < output && output+batch <= (2*9223372036854775807+1)',
                '0 < output_a && output_a+batch <= (2*9223372036854775807+1) && 0 < output_b && output_b+batch <= (2*9223372036854775807+1)')
    c=c.replace('CharArray::undef_full(output,batch)','CharArray::undef_full(output_a,batch) * CharArray::undef_full(output_b,batch)')
    c=c.replace('Ensure CharArray', 'Ensure __return==1 && CharArray')
    c=c.replace('CharArray::full(output@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A)))',
                'CharArray::full(output_a@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A))) * CharArray::full(output_b@pre,batch@pre,cvt_values(izp,m,ozp,sublist(0,batch@pre,A)))')
    # Output equality is a postcondition, never an input-value restriction.
    c=c.replace('Require outputs_related(cvt_values(izp,m,ozp,sublist(0,batch,A)),cvt_values(izp,m,ozp,sublist(0,batch,A))) && ','Require ')
    return '''#include "proof/bridge/bridge.h"
int equivalent(size_t batch,const int8_t* input,int8_t* output_a,int8_t* output_b,const struct xnn_qs8_cvt_params* params)
'''+c+'''
{
  test_neon(batch,input,output_a,params) /*@ where A=A, izp=izp, m=m, ozp=ozp, vf128=vf128, vf256=vf256, vf512=vf512 */;
  test_rvv(batch,input,output_b,params) /*@ where A=A, izp=izp, m=m, ozp=ozp, vf128=vf128, vf256=vf256, vf512=vf512 */;
  int result=compare_outputs(output_a,output_b,batch)
    /*@ where X=cvt_values(izp,m,ozp,sublist(0,batch,A)), Y=cvt_values(izp,m,ozp,sublist(0,batch,A)) */;
  return result;
}
'''

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--materialize',action='store_true');a=ap.parse_args()
    rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
    if a.materialize:
        (PKG/'proof/bridge/bridge.h').write_text(generated_bridge());(PKG/'spec.c').write_text(generated_spec())
    else:
        assert (PKG/'proof/bridge/bridge.h').read_text()==generated_bridge()
        assert (PKG/'spec.c').read_text()==generated_spec()
    include=rd/'include'
    bridge=include/'proof/bridge/bridge.h';bridge.parent.mkdir(parents=True,exist_ok=True)
    bridge.write_text(runtime_bridge((PKG/'proof/bridge/bridge.h').read_text()))
    states=[]
    for name,source in [('spec', (PKG/'spec.c').read_text()),
                        ('compare',frontend('neon',128)+'/*@ Import Coq Require Import observation */\n/*@ Extern Coq (outputs_related : list Z -> list Z -> Prop) */\n'+(PKG/'proof/bridge/compare.c').read_text()),
                        ('assert','void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */ {}\n')]:
        d=rd/name;d.mkdir(exist_ok=True);(d/'unit.c').write_text(source)
        cmd=['gcc','-E','-P','-CC','-nostdinc','-I'+str(include),'-I'+str(PKG),str(d/'unit.c'),'-o',str(d/'flat.c')]
        subprocess.run(cmd,check=True);states.append(dict(name=name+'-preprocess',argv=cmd,rc=0));(d/'qcp').mkdir(exist_ok=True)
        cmd=['timeout','900','prlimit','--as=103079215104',str(ROOT/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info',
             '--input-file='+str(d/'flat.c'),'--coq-output-dir='+str(d/'qcp'),'--coq-logic-path=Cvt'+name+'128',
             '-slp',str(PKG/'proof/strategies'),'qs8_array']
        r=subprocess.run(cmd,capture_output=True,timeout=930);(d/'qcp.log').write_bytes(r.stdout+r.stderr)
        states.append(dict(name=name,argv=cmd,rc=r.returncode));print(name,r.returncode)
    (rd/'status.json').write_text(json.dumps(states,indent=2)+'\n')
    return 0 if all(s['rc']==0 for s in states) else 1

if __name__=='__main__':sys.exit(main())
