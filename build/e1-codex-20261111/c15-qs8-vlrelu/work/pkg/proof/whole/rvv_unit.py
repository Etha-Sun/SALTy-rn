"""Comments-only pipeline invariant on the generated Bopt_fixed body."""
from pathlib import Path
import re
from neon_unit import PKG, PARAMS, BOUNDS


def unit(lib,out,vlen):
    out=Path(out);out.mkdir(parents=True,exist_ok=True); N=vlen//2
    t=(PKG/'proof/fixed-lowered/qs8-vlrelu.Bopt_fixed-rvv.lowered.c').read_text()
    signature,body=t[t.index('void test_rvv('):].split('{',1)
    struct=re.search(r'struct xnn_qs8_lrelu_params \{.*?\n\};',t,re.S)[0]
    withs='(A:list Z) (vf:Z->Z) ZP PM NM OZ'
    pre=('qlr_byte_list(A) && 0<batch && batch<=(2*9223372036854775807-6) && Zlength(A)==batch+7 && '
         'input!=0 && output!=0 && params!=0 && 0<input && 0<output && '
         'input+batch+7<=(2*9223372036854775807+2) && output+batch<=(2*9223372036854775807+2) && '
         f'qlr_byte_list(A) && vsl_ok({N},vf) && '+BOUNDS+' && '
         'CharArray::full(input,batch+7,A) * CharArray::undef_full(output,batch) * '+PARAMS)
    post=('CharArray::full(input@pre,batch@pre+7,A) * '
          'CharArray::full(output@pre,batch@pre,qlr_values(batch@pre,ZP,PM,NM,OZ,A)) * '+PARAMS)
    contract='/*@ With '+withs+' Require '+pre+' Ensure '+post+' */\n'
    body=re.sub(r'__riscv_vsetvl_e8m4\(batch\)',
                '__riscv_vsetvl_e8m4(batch) /*@ where vf=vf */',body)
    body=re.sub(r'(qcp_p_vle8_v_i8m4\([^;]+\))\s*;',
        r'\1 /*@ where b=input@pre,n=batch@pre+7,L=A */;',body)
    prefix=body[:body.index('    while (batch > 0) {')]
    scratch=[]
    for typ,name in re.findall(r'\b(vint8m4_t|vint16m8_t|vbool2_t) (\w+);',prefix):
        if name in ['vneg_mult','vy_c','vx_n']:continue
        arr='UShort'if typ=='vint16m8_t'else'UChar'
        scratch.append(f'{arr}Array::undef_full({name}.s,{N})')
    inv=('exists k (TC:list Z) (TN:list Z), '
         f'qlr_byte_list(A) && vsl_ok({N},vf) && '+BOUNDS+' && '
         'params==params@pre && params!=0 && Zlength(A)==batch@pre+7 && '
         '0<batch@pre && batch@pre<=(2*9223372036854775807-6) && '
         '0<input@pre && 0<output@pre && '
         'input@pre+batch@pre+7<=(2*9223372036854775807+2) && '
         'output@pre+batch@pre<=(2*9223372036854775807+2) && '
         f'izp8==ZP && positive_multiplier==0-PM && negative_multiplier==0-NM && output_zero_point==OZ && vlmax16=={N} && '
         f'0<=k && 0<=batch && 1<=vl_c && vl_c<={N} && 1<=vl_n && vl_n<={N} && '
         'k+vl_c+vl_n+batch==batch@pre && '
         'input==input@pre+(batch@pre-batch) && output==output@pre+k && '
         f'Zlength(TC)=={N}-vl_c && Zlength(TN)=={N}-vl_n && '
         'CharArray::full(input@pre,batch@pre+7,A) * '
         'CharArray::full(output@pre,k,qlr_values(k,ZP,PM,NM,OZ,A)) * '
         'CharArray::undef_full(output,batch@pre-k) * '+PARAMS+' * '
         f'UShortArray::full(vneg_mult.s,{N},rv_vmv_v_x_u16_list({N},0-NM)) * '
         f'UCharArray::full(vy_c.s,{N},app(qlr_bits(vl_c,ZP,PM,NM,OZ,sublist(k,batch@pre+7,A)),TC)) * '
         f'UCharArray::full(vx_n.s,{N},app(rv_vle_s8_list(vl_n,sublist(k+vl_c,batch@pre+7,A)),TN)) * '+
         ' * '.join(scratch))
    inv=inv.replace('exists k (TC:list Z)', 'exists (TC:list Z)')
    inv=re.sub(r'\bk\b','(batch@pre-batch-vl_c-vl_n)',inv)
    body=body.replace('    while (batch > 0) {','/*@ Inv '+inv+' */\n    while (batch > 0) {')
    prefix=f'''/*@ include strategies "qlr.strategies" */
/*@ Import Coq Require Import Qlr.Model Qlr.RvvTypes{vlen} */
/*@ Extern Coq (qlr_values:Z->Z->Z->Z->Z->list Z->list Z) (qlr_byte_list:list Z->Prop)
 (qlr_bits:Z->Z->Z->Z->Z->list Z->list Z)
 (UndefStructPredvint16m8_t:Z->Assertion) (UndefStructPredvint8m4_t:Z->Assertion)
 (UndefStructPredvbool2_t:Z->Assertion) */
typedef short int16_t;
#define assert(c) qcp_assert(c)
#define NULL ((void*)0)
#define __RISCV_VXRM_RNU 0
'''
    (out/'unit.c').write_text((lib/f'rvv/rvv_contracts_vlen{vlen}.h').read_text()+'\n'+prefix+struct+'\n'+signature+contract+'{'+body)
    return out/'unit.c'


if __name__=='__main__':
    import sys
    unit(Path(sys.argv[1]),Path(sys.argv[2]),int(sys.argv[3]))
