from environment import repo_root
"""Public RDMap contract generator. Kernel C tokens unchanged; annotations only."""
import pathlib,re,subprocess,json,argparse,hashlib,time
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
p=argparse.ArgumentParser();p.add_argument('--run-dir',required=True);p.add_argument('--vlen',type=int,choices=[128,256,512],default=128);p.add_argument('--timeout',type=int,default=7200);p.add_argument('--prepare-only',action='store_true');a=p.parse_args()
D=pathlib.Path(a.run_dir).resolve();assert not D.exists() or not any(D.iterdir());D.mkdir(parents=True,exist_ok=True);N=a.vlen//4
low=(P/'proof/lowered/rvv/qs8-vmul-minmax-fp32.Bopt-rvv.lowered.c').read_text();fn=low[low.index('void test_rvv('):];sig,body=fn.split('{',1)
b=(P/'proof/bridge/bridge.h').read_text();b=b[b.index('void test_rvv('):];contract=re.search(r'/\*@.*?\*/',b,re.S)[0].replace('C18_VLMAX',str(N))
assert re.sub(r'\s+','',sig)==re.sub(r'\s+','',b.split('/*@')[0])
params=' * '.join('store(&(params->scalar.'+f+'), '+t+', '+v+')' for f,t,v in [('a_zero_point','char','az'),('b_zero_point','char','bz'),('scale','float','sc'),('output_zero_point','short','oz'),('output_min','char','lo'),('output_max','char','hi')])
readA='qs8_rd_values(batch@pre,M,input_a@pre)';readB='qs8_rd_values(batch@pre,M,input_b@pre)'
inv='''/*@ Inv exists k VZ,
 k == batch@pre-batch && 0 <= k && 0 <= batch && batch <= batch@pre &&
 params == params@pre && a_zp == az && b_zp == bz &&
 vlmax == NN && bits32(scale) == bits32(sc) && bits32(out_zp) == bits32(Z_to_fp32(oz)) &&
 out_min == lo && out_max == hi && skip_min == qs8_skip_min(lo) && skip_max == qs8_skip_max(hi) &&
 VZ == rv_vfmv_v_f_list(NN,bits32(Z_to_fp32(oz))) && vsl_ok(NN,vf) && rd_typed(M) &&
 rd_window(M,input_a@pre,batch@pre+7) && rd_window(M,input_b@pre,batch@pre+7) &&
 input_a == input_a@pre+k && input_b == input_b@pre+k && output == output@pre+k &&
 UIntArray::full(vout_zp_vec.s,NN,VZ) * rd_mem(M) *
 CharArray::full(output@pre,k,qs8_rvv_list(az,bz,sc,oz,lo,hi,sublist(0,k,READA),sublist(0,k,READB))) *
 CharArray::undef_full(output,batch) * PARAMS */'''.replace('NN',str(N)).replace('READA',readA).replace('READB',readB).replace('PARAMS',params)
body='{'+body
body=body.replace('  for (; batch >= 2 * vlmax;',inv+'\n  for (; batch >= 2 * vlmax;').replace('  while (batch > 0)',inv+'\n  while (batch > 0)')
body=body.replace('size_t vl = __riscv_vsetvl_e8m2(batch);','size_t vl = __riscv_vsetvl_e8m2(batch) /*@ where vf = vf */;')
for dest,arr in [('va1','input_a'),('vb1','input_b'),('va2','input_a'),('vb2','input_b'),('va','input_a'),('vb','input_b')]:
 pat=r'(qcp_p_vle8_v_i8m2\(&'+dest+r', [^;]+\))'
 ann=f' /*@ where b={arr}@pre,n=batch@pre+7,L=qs8_rd_values(batch@pre+7,M,{arr}@pre) */'
 body,nsub=re.subn(pat,lambda m:m[1]+ann,body);assert nsub==1
# Expose only the definition of the existing read-window precondition, without adding a condition.
fn=sig+contract+'\n'+body
assert contract in fn
def toks(x):return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',x,flags=re.S))
assert toks(fn)==toks(low[low.index('void test_rvv('):])
# The textual bridge target remains pinned, plus a checked definitional expansion of qs8_rd_inputs.
head='''typedef signed char int8_t; typedef unsigned char uint8_t;
typedef short int16_t; typedef unsigned short uint16_t; typedef int int32_t; typedef unsigned int uint32_t;
typedef unsigned long long size_t; typedef _Bool bool;
#define NULL ((void*)0)
#define __RISCV_VXRM_RDN 2
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
#define assert(c) qcp_assert(c)
'''
head+=(P/'proof/frontend/params.h').read_text()+f'\n#include "{L}/rvv/rvv_contracts_vlen{a.vlen}.h"\n'
head+='''/*@ Import Coq Require Import Qs8Model.KernelModel Qs8Model.MemoryModel Qs8Model.BorrowWindow */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion) (rd_erase_z : Z -> RDMap -> Z -> RDMap) (rd_window : RDMap -> Z -> Z -> Prop)
 (rd_typed : RDMap -> Prop) (qs8_rd_values : Z -> RDMap -> Z -> list Z)
 (qs8_rd_inputs : RDMap -> Z -> Z -> Z -> Prop)
 (qs8_rvv_list : Z -> Z -> fp32 -> Z -> Z -> Z -> list Z -> list Z -> list Z)
 (Z_to_fp32 : Z -> fp32) (qs8_skip_min : Z -> Z) (qs8_skip_max : Z -> Z) */
'''
S=P/'proof/strategies/public';head+=f'/*@ include strategies "{S}/public.strategies" */\n'
(D/'unit.c').write_text(head+fn);(D/'bridge-contract.txt').write_text(contract)
subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(D/'unit.c'),'-o',str(D/'flat.c')],check=True)
status={'vlen':a.vlen,'partial':True,'passed':False,'whole_kernel_proved':False,'kernel_tokens_unchanged':True,'public_readonly_overlap_supported':True,'contract_text_identical_to_bridge':True,'flat_sha256':hashlib.sha256((D/'flat.c').read_bytes()).hexdigest()}
if a.prepare_only:status['rc']=3;status['mode']='prepare-only'
else:
 (D/'qcp').mkdir();cmd=['prlimit','--as=17179869184:17179869184','--','timeout',str(a.timeout),str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(D/'flat.c'),'--coq-output-dir='+str(D/'qcp'),'--coq-logic-path=Qs8Public','-slp',str(S),'public']
 t=time.time();q=subprocess.run(cmd,capture_output=True,timeout=a.timeout+30);(D/'qcp.log').write_bytes(q.stdout+q.stderr);status.update(command=cmd,qcp_rc=q.returncode,seconds=time.time()-t,rc=3 if q.returncode==0 else q.returncode)
(D/'status.json').write_text(json.dumps(status,indent=2));print(json.dumps(status,indent=2));raise SystemExit(status['rc'])
