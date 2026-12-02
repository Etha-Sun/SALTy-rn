"""Comments-only annotations on the rule-generated NEON kernel."""
from pathlib import Path
import re

PKG=Path(__file__).resolve().parents[2]
PARAMS=' * '.join('store(&(params->scalar.'+field+'),int,'+value+')' for field,value in [
    ('input_zero_point','ZP'),('positive_multiplier','PM'),
    ('negative_multiplier','NM'),('output_zero_point','OZ')])
BOUNDS='-128<=ZP && ZP<=127 && 1<=PM && PM<=32768 && -32767<=NM && NM<=32768 && NM!=0 && -128<=OZ && OZ<=127'
VECTORS=' * '.join('UShortArray::full('+name+'.s,8,n_vdupq_n_s16('+value+'))' for name,value in [
    ('vinput_zero_point','ZP'),('vpositive_multiplier','0-PM'),
    ('vnegative_multiplier','0-NM'),('voutput_zero_point','OZ')])
K='(batch@pre-batch)'
PURE=('qlr_byte_list(A) && sizeof(int8_t)==1 && Zlength(A)==batch@pre+7 && 0<batch@pre && batch@pre<=(2*9223372036854775807-6) && '+BOUNDS+
      ' && params==params@pre && params!=0 && 0<input@pre && 0<output@pre && '
      'input@pre+batch@pre+7<=(2*9223372036854775807+2) && output@pre+batch@pre<=(2*9223372036854775807+2) && '
      '0<=batch && batch<=batch@pre && input==input@pre+'+K+' && output==output@pre+'+K)
RESOURCE=('CharArray::full(input@pre,batch@pre+7,A) * CharArray::full(output@pre,'+K+
          ',qlr_values('+K+',ZP,PM,NM,OZ,A)) * CharArray::undef_full(output,batch) * '+PARAMS+' * '+VECTORS)


def unit(lib,out):
    out=Path(out); out.mkdir(parents=True,exist_ok=True)
    normalized=(PKG/'proof/neon-lowered/neon-shim-input.normalized.c').read_text()
    start=normalized.index('void test_neon(')
    body=normalized[start:]
    signature,code=body.split('{',1)
    contract='''/*@ With (A:list Z) ZP PM NM OZ
 Require qlr_byte_list(A) && sizeof(int8_t)==1 && batch % sizeof(int8_t)==0 && 0<batch && batch<=(2*9223372036854775807-6) && Zlength(A)==batch+7 &&
  input!=0 && output!=0 && params!=0 && 0<input && 0<output &&
  input+batch+7<=(2*9223372036854775807+2) && output+batch<=(2*9223372036854775807+2) &&
  '''+BOUNDS+' && CharArray::full(input,batch+7,A) * CharArray::undef_full(output,batch) * '+PARAMS+'''
 Ensure CharArray::full(input@pre,batch@pre+7,A) *
  CharArray::full(output@pre,batch@pre,qlr_values(batch@pre,ZP,PM,NM,OZ,A)) * '''+PARAMS+' */\n'
    ann='/*@ Inv '+PURE+' && '+RESOURCE+' */\n'
    anchor='  for (; batch >= 8 * sizeof(int8_t); batch -= 8 * sizeof(int8_t)) {'
    assert code.count(anchor)==1
    code=code.replace(anchor,ann+anchor)
    bitfacts=('exists b4 b2 b1, 0<=b4 && b4<=1 && 0<=b2 && b2<=1 && 0<=b1 && b1<=1 && '
              'batch==4*b4+2*b2+b1 && (batch & (4*sizeof(int8_t)))==4*b4 && (batch & (2*sizeof(int8_t)))==2*b2 && (batch & (1*sizeof(int8_t)))==b1 && ')
    code=code.replace('  if (batch != 0) {','/*@ Assert '+ ' || '.join('('+PURE+' && batch=='+str(j)+' && '+RESOURCE+')' for j in range(8)) +' */\n  if (batch != 0) {')
    code=code.replace('qcpo_vld1_s8(&vx, input);',
        'qcpo_vld1_s8(&vx, input) /*@ where base=input@pre,n=batch@pre+7,idx=batch@pre-batch,L=A */;')
    code=code.replace('qcpo_vst1_s8(output, &vy);','qcpo_vst1_s8(output, &vy) /*@ where m=batch */;')
    code=code.replace('qcpo_vst1_lane_u32((void*) output, &qcpv_h3, 0);',
        'qcpo_vst1_lane_u32((void*) output, &qcpv_h3, 0) /*@ where m=batch */;')
    code=code.replace('qcpo_vst1_lane_u16((void*) output, &qcpv_h4, 0);',
        'qcpo_vst1_lane_u16((void*) output, &qcpv_h4, 0) /*@ where m=2 */;')
    code=code.replace('qcpo_vst1_lane_s8(output, &vy, 0);',
        'qcpo_vst1_lane_s8(output, &vy, 0) /*@ where m=1 */;')
    struct=re.search(r'struct xnn_qs8_lrelu_params \{.*?\n\};',normalized,re.S)[0]
    assert_hdr=(lib/'rvv/rvv_contracts_vlen128.h').read_text().split('void qcp_assert(int c)',1)[1]
    assert_hdr='void qcp_assert(int c)'+assert_hdr
    prefix='''/*@ include strategies "qlr.strategies" */
/*@ Import Coq Require Import Qlr.Model */
/*@ Extern Coq (qlr_values:Z->Z->Z->Z->Z->list Z->list Z) (qlr_byte_list:list Z->Prop)
 (UndefStructPredint16x8_t:Z->Assertion) (UndefStructPreduint16x8_t:Z->Assertion)
 (UndefStructPredint8x8_t:Z->Assertion) (UndefStructPreduint16x4_t:Z->Assertion)
 (UndefStructPreduint32x2_t:Z->Assertion) */
'''
    source=(lib/'neon/neon_contracts.h').read_text()+'\n'+prefix+struct+'\n'+assert_hdr+'\n'+signature+contract+'{'+code
    (out/'unit.c').write_text(source)
    return out/'unit.c'


if __name__=='__main__':
    import sys
    unit(Path(sys.argv[1]),Path(sys.argv[2]))
