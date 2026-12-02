from environment import repo_root
"""Diagnostic QCP unit for the original Bopt; all edits to its body are annotations only."""
import pathlib,re,subprocess,json,sys
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
D=pathlib.Path(sys.argv[1]).resolve();D.mkdir(parents=True,exist_ok=True)
v=int(sys.argv[2]) if len(sys.argv)>2 else 128;N=v//4
limit=int(sys.argv[3]) if len(sys.argv)>3 else 900
low=(P/'proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c').read_text();fn=low[low.index('void test_rvv('):]
params=' * '.join('store(&(params->scalar.'+field+'), '+typ+', '+val+')' for field,typ,val in [('a_zero_point','char','az'),('b_zero_point','char','bz'),('scale','float','sc'),('output_zero_point','short','oz'),('output_min','char','lo'),('output_max','char','hi')])
contract='''/*@ With (A : list Z) (B : list Z) (az : Z) (bz : Z) (sc : fp32) (oz : Z) (lo : Z) (hi : Z) (vf : Z -> Z)
Require batch != 0 && batch % sizeof(int8_t) == 0 && input_a != 0 && input_b != 0 && output != 0 &&
 Zlength(A) == batch && Zlength(B) == batch && vsl_ok(NN, vf) &&
 -128 <= az && az <= 127 && -128 <= bz && bz <= 127 && -32768 <= oz && oz <= 32767 &&
 -128 <= lo && lo <= 127 && -128 <= hi && hi <= 127 &&
 CharArray::full(input_a, batch, A) * CharArray::full(input_b, batch, B) * CharArray::undef_full(output, batch) * PARAMS
Ensure CharArray::full(input_a@pre, batch@pre, A) * CharArray::full(input_b@pre, batch@pre, B) *
 CharArray::full(output@pre, batch@pre, qs8_rvv_list(az,bz,sc,oz,lo,hi,A,B)) * PARAMS */'''.replace('NN',str(N)).replace('PARAMS',params)
inv='''/*@ Inv exists k VZ,
 VZ == rv_vfmv_v_f_list(NN,bits32(Z_to_fp32(oz))) && k == batch@pre - batch && 0 <= k && 0 <= batch && batch <= batch@pre &&
 params == params@pre && a_zp == az && b_zp == bz && output_zero_point_dummy == oz &&
 vlmax == NN && bits32(scale) == bits32(sc) && bits32(out_zp) == bits32(Z_to_fp32(oz)) && out_min == lo && out_max == hi &&
 skip_min == qs8_skip_min(lo) && skip_max == qs8_skip_max(hi) &&
 Zlength(A) == batch@pre && Zlength(B) == batch@pre && vsl_ok(NN,vf) &&
 input_a == input_a@pre + k && input_b == input_b@pre + k && output == output@pre + k &&
 UIntArray::full(vout_zp_vec.s, NN, VZ) *
 CharArray::full(input_a@pre,k,sublist(0,k,A)) * CharArray::full(input_a,batch,sublist(k,batch@pre,A)) *
 CharArray::full(input_b@pre,k,sublist(0,k,B)) * CharArray::full(input_b,batch,sublist(k,batch@pre,B)) *
 CharArray::full(output@pre,k,qs8_rvv_list(az,bz,sc,oz,lo,hi,sublist(0,k,A),sublist(0,k,B))) *
 CharArray::undef_full(output,batch) * PARAMS */'''.replace(' && output_zero_point_dummy == oz','').replace('NN',str(N)).replace('PARAMS',params)
fn=fn.replace('{',contract+'\n{',1).replace('  for (; batch >= 2 * vlmax;',inv+'\n  for (; batch >= 2 * vlmax;').replace('  while (batch > 0)',inv+'\n  while (batch > 0)')
# Bind the general load-window contract to the remaining input array, not its empty prefix.
for dest,arr in [('va1','input_a'),('vb1','input_b'),('va2','input_a'),('vb2','input_b'),('va','input_a'),('vb','input_b')]:
 pat=r'(qcp_p_vle8_v_i8m2\(&'+dest+r', [^;]+\))'
 vals='A' if arr=='input_a' else 'B'
 ann=' /*@ where b = '+arr+', n = batch, L = sublist(batch@pre-batch,batch@pre,'+vals+') */'
 fn,nsub=re.subn(pat,lambda m:m[1]+ann,fn)
 assert nsub==1,(dest,nsub)
# Exact body-token preservation: comment insertion only.
def toks(x):return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',x,flags=re.S))
assert toks(fn)==toks(low[low.index('void test_rvv('):])
head='''typedef signed char int8_t; typedef unsigned char uint8_t;
typedef short int16_t; typedef unsigned short uint16_t;
typedef int int32_t; typedef unsigned int uint32_t;
typedef unsigned long long size_t;
typedef _Bool bool;
#define NULL ((void*)0)
#define __RISCV_VXRM_RDN 2
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
'''
head+=(P/'proof/frontend/params.h').read_text()
head+=f'#include "{L}/rvv/rvv_contracts_vlen{v}.h"\n'
head+='/*@ include strategies "'+str(P/'proof/strategies/qs8_array.strategies')+'" */\n'
head+='''/*@ Import Coq Require Import Qs8Model.KernelModel */
/*@ Extern Coq (qs8_rvv_list : Z -> Z -> fp32 -> Z -> Z -> Z -> list Z -> list Z -> list Z)
 (Z_to_fp32 : Z -> fp32) (qs8_skip_min : Z -> Z) (qs8_skip_max : Z -> Z) */
'''
(D/'unit.c').write_text(head+fn)
subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(D/'unit.c'),'-o',str(D/'flat.c')],check=True)
(D/'qcp').mkdir(exist_ok=True)
cmd=['prlimit','--as=103079215104:103079215104','--','timeout',str(limit),str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(D/'flat.c'),'--coq-output-dir='+str(D/'qcp'),'--coq-logic-path=Qs8Rvv','-slp',str(P/'proof/strategies'),'qs8_array']
p=subprocess.run(cmd,capture_output=True,timeout=limit+30)
(D/'qcp.log').write_bytes(p.stdout+p.stderr)
(D/'status.json').write_text(json.dumps({'command':cmd,'rc':p.returncode,'diagnostic_only':True,'proof_complete':False},indent=2));print('QCP rc',p.returncode);print((p.stdout+p.stderr).decode(errors='replace')[-2000:])
