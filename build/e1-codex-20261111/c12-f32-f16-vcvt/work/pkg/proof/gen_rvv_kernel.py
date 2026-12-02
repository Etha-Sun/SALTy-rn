#!/usr/bin/env python3
"""Add proof comments to approved rule output; library contracts are included verbatim."""
import pathlib,json,re,subprocess,argparse
P=pathlib.Path(__file__).resolve().parents[1]
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
def generate(vlen,out):
 out=pathlib.Path(out);out.mkdir(parents=True,exist_ok=True)
 L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);cap=vlen//4
 src=(P/'proof/lowered-rvv/f32-f16-vcvt.Bopt-rvv.lowered.c').read_text();src=src[src.index('void test_rvv('):];brace=src.index('{');sig,raw=src[:brace],src[brace:];body=raw
 pre='''/*@ With (F : list fp32) (vchoose : Z -> Z)
 Require sizeof(float)==4 && sizeof(unsigned short)==2 && 0 < batch && batch % 4 == 0 && input != 0 && output != 0 &&
         0 <= input && (size_t)input + batch <= (2 * 9223372036854775807 + 2) &&
         0 <= output && (size_t)output + batch/2 <= (2 * 9223372036854775807 + 2) &&
         vsl_ok(@C@, vchoose) && FloatArray::full(input, batch/4, F) * UShortArray::undef_full(output, batch/4)
 Ensure FloatArray::full(input@pre, batch@pre/4, F) *
        UShortArray::full(output@pre, batch@pre/4, c12_bmap(F)) */'''.replace('@C@',str(cap))
 inv='''/*@ Inv Assert exists V,
  sizeof(float)==4 && sizeof(unsigned short)==2 && n == batch@pre/4 && batch == batch@pre && 0 < n &&
  input == input@pre && output == output@pre && params == params@pre &&
  0 <= input && (size_t)input + 4*n <= (2 * 9223372036854775807 + 2) &&
  0 <= output && (size_t)output + 2*n <= (2 * 9223372036854775807 + 2) &&
  vsl_ok(@C@, vchoose) && 1 <= vl && vl <= @C@ && vl <= i && i <= n &&
  c12_loaded(i,vl,F,V) &&
  FloatArray::full(input, batch/4, F) *
  UShortArray::full(output, i-vl, c12_bmap(sublist(0,i-vl,F))) *
  UShortArray::undef_full(output+i-vl,n-i+vl) *
  UIntArray::full(vx.s,@C@,V) */
'''.replace('@C@',str(cap))
 body=body.replace('  while (i < n) {',inv+'  while (i < n) {')
 body=re.sub(r'(__riscv_vsetvl_e32m8\([^;]+\))\s*;',r'\1 /*@ where vf = vchoose */;',body)
 # Default array matcher has all b,n,L information; give it the immutable base explicitly.
 body=body.replace('qcp_p_vle32_v_f32m8(&vx, input, vl);','qcp_p_vle32_v_f32m8(&vx, input, vl) /*@ where b = input, n = batch/4, L = F */;')
 body=body.replace('qcp_p_vle32_v_f32m8(&next_vx, input + i, next_vl);','qcp_p_vle32_v_f32m8(&next_vx, input + i, next_vl) /*@ where b = input, n = batch/4, L = F */;')
 # A proved local-storage view cut preserves the surrounding frame.
 def view(m):
  indent,ty,var=m.groups();arr='UCharArray' if ty=='vbool4_t' else ('UShortArray' if ty=='vuint16m4_t' else 'UIntArray')
  return m.group(0)+'\n'+indent+'/*@ UndefStructPred'+ty+'(&'+var+') which implies '+arr+'::undef_full('+var+'.s,'+str(cap)+') */'
 body=re.sub(r'(?m)^( *)(vfloat32m8_t|vuint32m8_t|vuint16m4_t|vbool4_t) (\w+);',view,body)
 assert tokens(body)==tokens(raw),'non-comment change rejected'
 h=(L/f'rvv/rvv_contracts_vlen{vlen}.h').read_text()
 types='From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.\n'
 for ty,arr in [('vfloat32m8_t','UIntArray'),('vuint32m8_t','UIntArray'),('vuint16m4_t','UShortArray'),('vbool4_t','UCharArray')]:
  types+='Definition UndefStructPred'+ty+' (p:Z):Assertion := '+arr+'.undef_full &(p # "'+ty+'" ->ₛ "s") '+str(cap)+'.\n'
 (out/'Types.v').write_text(types)
 text=h+'\n/*@ Import Coq Require Import C12Rvv'+str(vlen)+'.Types */\n'+'''\n/*@ include strategies "c12_arrays.strategies" */
/*@ Import Coq Require Import C12.KernelModel */
/*@ Extern Coq (c12_bmap : list fp32 -> list Z)
                  (c12_loaded : Z -> Z -> list fp32 -> list Z -> Prop) */
#define assert(x) qcp_assert(x)
#define UINT32_C(x) x##U
#define UINT16_C(x) x
#define NULL 0
'''+sig+pre+'\n'+body
 (out/'unit.c').write_text(text)
 r=subprocess.run([json.loads((P/'ledger.json').read_text())['host_tools']['gcc'],'-E','-P','-CC','-nostdinc',str(out/'unit.c'),'-o',str(out/'flat.c')],capture_output=True,text=True);assert r.returncode==0,r.stderr
 return out/'flat.c'
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--vlen',type=int,default=128);ap.add_argument('--out-dir',required=True);a=ap.parse_args();print(generate(a.vlen,a.out_dir))
