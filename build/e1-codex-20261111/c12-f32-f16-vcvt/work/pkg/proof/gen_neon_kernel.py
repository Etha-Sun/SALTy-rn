#!/usr/bin/env python3
import pathlib,json,re,subprocess,argparse
P=pathlib.Path(__file__).resolve().parents[1]
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
def generate(out):
 out=pathlib.Path(out);out.mkdir(parents=True,exist_ok=True);L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path'])
 src=(P/'proof/lowered-neon-preprocessed/unit.normalized.c').read_text();src=src[src.index('void test_neon('):];brace=src.index('{');sig,raw=src[:brace],src[brace:];body=raw
 top='''/*@ With (F : list fp32)
 Require sizeof(float)==4 && sizeof(unsigned short)==2 && sizeof(unsigned char)==1 && 0<batch && batch%4==0 && input!=0 && output!=0 &&
  0 <= (size_t)input && (size_t)input+batch+12 <= (2*9223372036854775807+2) &&
  0 <= (size_t)output && (size_t)output+batch/2 <= (2*9223372036854775807+2) &&
  Zlength(F)==batch/4 && FloatArray::mixed_full(input,batch/4+3,some_pre(F,3)) * UShortArray::undef_full(output,batch/4)
 Ensure FloatArray::mixed_full(input@pre,batch@pre/4+3,some_pre(F,3)) * UShortArray::full(output@pre,batch@pre/4,c12_amap(F)) */'''
 consts=[]
 for fn,var,arg in re.findall(r'qcpo_(vdupq_n_\w+)\(&([\w]+), ([^;]+)\);',body):
  ar='UShortArray' if fn.endswith('u16') else 'UIntArray';n=8 if ar=='UShortArray' else 4
  consts.append(ar+'::full('+var+'.s,'+str(n)+',n_'+fn+'('+arg+'))')
 pure='sizeof(float)==4 && sizeof(unsigned short)==2 && sizeof(unsigned char)==1 && 0<=batch && batch%4==0 && batch<=batch@pre && params==params@pre && output==output@pre && 4*k+batch==batch@pre && 0<=k && (size_t)input==(size_t)input@pre+4*k && (size_t)o==(size_t)output@pre+2*k && Zlength(F)==batch@pre/4 && (size_t)input@pre+batch@pre+12<=(2*9223372036854775807+2) && (size_t)output@pre+batch@pre/2<=(2*9223372036854775807+2)'
 heap='FloatArray::mixed_full(input@pre,batch@pre/4+3,some_pre(F,3)) * UShortArray::full(output@pre,k,c12_amap(sublist(0,k,F))) * UShortArray::undef_full(o,batch/4) * '+' * '.join(consts)
 inv='/*@ Inv Assert exists k, '+pure+' && '+heap+' */\n'
 for anchor in ['  for (; batch >= 8 * sizeof(float); batch -= 8 * sizeof(float)) {','  for (; batch >= 4 * sizeof(float); batch -= 4 * sizeof(float)) {']:
  assert body.count(anchor)==1;body=body.replace(anchor,inv+anchor)
 tail='/*@ Assert exists k, '+pure+' && 4<=batch && batch<=12 && (batch==4 || batch==8 || batch==12) && '+heap+' */\n'
 body=body.replace('    qcp_assert(batch % sizeof(float) == 0);',tail+'    qcp_assert(batch % sizeof(float) == 0);')
 # Immutable base/window: a variable offset is supplied to the shared mixed load.
 body=re.sub(r'(qcpo_vld1q_f32\(&\w+, input\));',r'\1 /*@ where base=input@pre,n=batch@pre/4+3,idx=((size_t)input-(size_t)input@pre)/4,S=some_pre(F,3) */;',body)
 # Align the byte-store suffix with the subsequent uint16 pointer increment.
 call='qcpo_vst1_lane_u32((void*) o, &qcpv_h41, 0); o += 2;'
 assert body.count(call)==1
 body=body.replace(call,'qcpo_vst1_lane_u32((void*) o, &qcpv_h41, 0) /*@ where m=batch/2 */;\n/*@ UCharArray::undef_full((unsigned char*)o+4,batch/2-4) which implies UCharArray::undef_full(o+2,batch/2-4) */\n o += 2;')
 # Only a memory-view proof cut; no C execution or intrinsic contract is changed.
 anchor='    if (batch & (2 * sizeof(float))) {'
 body=body.replace(anchor,'/*@ batch%4==0 && 4<=batch && batch<=12 && UShortArray::undef_full(o,batch/4) which implies aligned_2((size_t)o) && UCharArray::undef_full(o,batch/2) */\n'+anchor)
 specs={'float32x4_t':('UIntArray',4),'uint32x4_t':('UIntArray',4),'uint16x8_t':('UShortArray',8),'uint16x4_t':('UShortArray',4),'uint32x2_t':('UIntArray',2)}
 def view(m):
  indent,ty,var=m.groups();arr,n=specs[ty]
  return m.group(0)+'\n'+indent+'/*@ UndefStructPred'+ty+'(&'+var+') which implies '+arr+'::undef_full('+var+'.s,'+str(n)+') */'
 body=re.sub(r'(?m)^( *)('+ '|'.join(specs) +r') (\w+);',view,body)
 assert tokens(body)==tokens(raw)
 types='From Coq Require Import ZArith String.\nFrom SimpleC.SL Require Import Mem SeparationLogic.\nImport Snaive_C_Rules64.\nLocal Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.\n'
 for ty,(arr,n) in specs.items():types+='Definition UndefStructPred'+ty+' (p:Z):Assertion := '+arr+'.undef_full &(p # "'+ty+'" ->ₛ "s") '+str(n)+'.\n'
 (out/'Types.v').write_text(types)
 # The lowering makes both inputs and the result distinct for these calls.
 calls=re.findall(r'(qcpo_(?:vcombine_u16|vext_u16))\(&([A-Za-z0-9_]+), &([A-Za-z0-9_]+), &([A-Za-z0-9_]+)(?:, 2)?\);',body)
 assert len(calls)==5
 assert all(len({dst,a0,a1})==3 for fn,dst,a0,a1 in calls)
 # The same-address overload is inapplicable: all four combines have distinct
 # operands. Select the original two-input declaration verbatim from the
 # provider; retain every other line unchanged. No intrinsic contract is added.
 provider=(L/'neon/neon_contracts.h').read_text()
 skipped=[line for line in provider.splitlines(keepends=True) if any(line.startswith('void '+fn+'(') for fn in ['qcpo_vcombine_u16','qcpo_vext_u16']) and '/*@ same With' in line]
 assert len(skipped)==2
 for line in skipped:provider=provider.replace(line,'')
 (out/'contract-selection.json').write_text(json.dumps({'provider':str(L/'neon/neon_contracts.h'),'excluded_overloads':skipped,'reason':'All combine/extract operands are distinct (including the generated copy); exact original default declarations retained'},indent=2)+'\n')
 text=provider+'''\n/*@ include strategies "c12_arrays.strategies" */
/*@ include strategies "neon_array.strategies" */
/*@ Import Coq Require Import C12.KernelModel C12Neon.Types */
/*@ Extern Coq (c12_amap : list fp32 -> list Z) (aligned_2 : Z -> Prop) */
void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;
'''+sig+top+'\n'+body
 (out/'unit.c').write_text(text)
 r=subprocess.run([json.loads((P/'ledger.json').read_text())['host_tools']['gcc'],'-E','-P','-CC','-nostdinc','-I',str(L/'neon'),str(out/'unit.c'),'-o',str(out/'flat.c')],capture_output=True,text=True);assert r.returncode==0,r.stderr
 return out/'flat.c'
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--out-dir',required=True);a=ap.parse_args();print(generate(a.out_dir))
