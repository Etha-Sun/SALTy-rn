#!/usr/bin/env python3
"""Compare the actual QCP declarations, including every named alternative.

Token equality permits whitespace and ordinary comment differences only.
Missing reviewed contracts keep the result partial; no replacement is created.
"""
from pathlib import Path
import argparse,hashlib,json,re
PKG=Path(__file__).resolve().parents[1]
ROOT=Path('/srv/home/yuechunsun/tools/lean')
LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.6.6'

def canonical(s):
    s=re.sub(r'/\*(?!@).*?\*/|//[^\n]*','',s,flags=re.S)
    return re.findall(r'[A-Za-z_]\w*|\d+|==|!=|<=|>=|->|&&|\|\||[^\s]',s)

def declarations(s,name):
    pattern=r'^[ \t]*((?:void|size_t|uint32_t|int)\s+'+re.escape(name)+r'\s*\([^;{}]*?\)\s*/\*@.*?\*/\s*;)'
    return re.findall(pattern,s,re.M|re.S)

def calls(s,name):
    start=s.index('void '+name+'(');s=s[s.index('\n{',start):]
    s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
    return sorted(set(re.findall(r'\b((?:qcpo_|qcp_p_|qcp_copy_|__riscv_|qcp_assert)\w*)\s*\(',s)))

def run(a_unit,b_root,spec_root,out):
    a=Path(a_unit).read_text();records=[];missing=[];mutations=0
    units=[('A',v,a,PKG/'proof/lowered-neon/x32-packw-gemm-goi.A-neon.normalized.c','test_neon') for v in (128,256,512)]
    for v in (128,256,512):
        units.append(('B_fixed',v,(Path(b_root)/f'v{v}/kernel.c').read_text(),PKG/'proof/lowered-fixed/x32-packw-gemm-goi.Bopt_fixed-rvv.lowered.c','test_rvv'))
    for side,v,actual,native,fn in units:
        library=(LIB/('neon/neon_contracts.h' if side=='A' else f'rvv/rvv_contracts_vlen{v}.h')).read_text()
        if side=='B_fixed': library += '\n'+(LIB/f'rvv/rvv_sparse_contracts_vlen{v}.h').read_text()
        for name in sorted(set(calls(native.read_text(),fn)+calls(actual,fn))):
            provider=(LIB/f'rvv/rvv_contracts_vlen{v}.h').read_text() if name=='qcp_assert' else library
            expected=declarations(provider,name);got=declarations(actual,name)
            if not expected:
                missing.append(dict(side=side,vlen=v,name=name));continue
            assert len(expected)==len(got),(side,v,name,'declaration count',len(expected),len(got))
            for index,(e,g) in enumerate(zip(expected,got)):
                assert canonical(e)==canonical(g),(side,v,name,index,'actual contract differs')
                assert canonical(e+' \n')==canonical(g)
                mutants=[e.replace('Require','Require 0 == 1 &&',1),e.replace('Ensure','Ensure 0 == 1 &&',1),e.replace(name,name+'_MUT',1)]
                for m in mutants:
                    assert m!=e and canonical(m)!=canonical(g),(side,v,name,index,'mutation escaped')
                    mutations+=1
                records.append(dict(side=side,vlen=v,name=name,alternative=index,sha256=hashlib.sha256(e.encode()).hexdigest()))
        spec=(Path(spec_root)/f'v{v}/spec.c').read_text()
        # Full kernel signature, With/Require/Ensure are compared together.
        def kernel_contract(text):
            p=text.index('void '+fn+'(');return text[p:text.index('*/',p)+2]
        e,g=kernel_contract(actual),kernel_contract(spec)
        assert canonical(e)==canonical(g),(side,v,'kernel bridge differs')
        for token in ('Require','Ensure'):
            m=e.replace(token,token+' 0 == 1 &&',1)
            assert m!=e and canonical(m)!=canonical(g);mutations+=1
    assert all(m['name']=='qcp_p_vsse32_v_u32m2' for m in missing),missing
    result=dict(partial=bool(missing),whole_kernel_proved=False,scope='Actual source contracts plus available intrinsic declarations, not whole-source VC closure',available_declarations_checked=len(records),mutation_rejections=mutations,records=records,missing=missing,library=str(LIB),library_sha256=hashlib.sha256((LIB/'SHA256SUMS').read_bytes()).hexdigest())
    Path(out).write_text(json.dumps(result,indent=2)+'\n');return result
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--a-unit',required=True);ap.add_argument('--b-root',required=True);ap.add_argument('--spec-root',required=True);ap.add_argument('--out',required=True);args=ap.parse_args()
    r=run(args.a_unit,args.b_root,args.spec_root,args.out)
    print(json.dumps({k:r[k] for k in ['partial','available_declarations_checked','mutation_rejections','missing']}))
    raise SystemExit(3 if r['partial'] else 0)
