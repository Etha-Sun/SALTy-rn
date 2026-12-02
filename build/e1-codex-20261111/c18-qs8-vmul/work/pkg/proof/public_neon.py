from environment import repo_root
"""Generate public overlap-domain NEON goals; annotations only."""
import pathlib,re,subprocess,json,argparse,hashlib,time
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
p=argparse.ArgumentParser();p.add_argument('--run-dir',required=True);p.add_argument('--timeout',type=int,default=7200);p.add_argument('--prepare-only',action='store_true');a=p.parse_args()
D=pathlib.Path(a.run_dir).resolve();assert not D.exists() or not any(D.iterdir());D.mkdir(parents=True,exist_ok=True)
low=(P/'proof/lowered/neon/neon-unit-v16b.normalized.c').read_text();fn=low[low.index('void test_neon('):];sig,body=fn.split('{',1)
b=(P/'proof/bridge/bridge.h').read_text();b=b[b.index('void test_neon('):];contract=re.search(r'/\*@.*?\*/',b,re.S)[0]
assert re.sub(r'\s+','',sig)==re.sub(r'\s+','',b.split('/*@')[0])
params=' * '.join('store(&(params->scalar.'+f+'), '+t+', '+v+')' for f,t,v in [('a_zero_point','char','az'),('b_zero_point','char','bz'),('scale','float','sc'),('output_zero_point','short','oz'),('output_min','char','lo'),('output_max','char','hi')])
regs=' * '.join(f'{t}Array::full({name}.s,{n},{v})' for t,name,n,v in [('UChar','va_zero_point',8,'n_vdup_n_s8(az)'),('UChar','vb_zero_point',8,'n_vdup_n_s8(bz)'),('UInt','vscale',4,'n_vdupq_n_f32(sc)'),('UInt','vmagic_bias',4,'n_vdupq_n_f32(qm_magic)'),('UInt','vmagic_bias_less_output_zero_point',4,'n_vdupq_n_s32(1262485504-oz)'),('UChar','voutput_min',8,'n_vdup_n_s8(lo)'),('UChar','voutput_max',8,'n_vdup_n_s8(hi)')])
inv='''/*@ Inv exists k,
 k == batch@pre-batch && 0 <= k && 0 <= batch && batch <= batch@pre &&
 input_a == input_a@pre+k && input_b == input_b@pre+k && output == output@pre+k && params == params@pre &&
 rd_window(M,input_a@pre,batch@pre+7) && rd_window(M,input_b@pre,batch@pre+7) && rd_typed(M) &&
 REGS * rd_mem(M) * PARAMS *
 CharArray::full(output@pre,k,qs8_neon_list(az,bz,sc,oz,lo,hi,sublist(0,k,qs8_rd_values(batch@pre,M,input_a@pre)),sublist(0,k,qs8_rd_values(batch@pre,M,input_b@pre)))) *
 CharArray::undef_full(output,batch) */'''.replace('REGS',regs).replace('PARAMS',params)
body='{'+body;body=body.replace('  for (; batch >= 8 * sizeof(int8_t);',inv+'\n  for (; batch >= 8 * sizeof(int8_t);')
tail=inv.replace('/*@ Inv exists k,','/*@ Assert exists k b4 b2 b1,').replace('k == batch@pre-batch &&', '''0 < batch && batch < 8 && 0 <= b4 && b4 <= 1 && 0 <= b2 && b2 <= 1 && 0 <= b1 && b1 <= 1 &&
 batch == 4*b4+2*b2+b1 && (batch & 4) == 4*b4 && (batch & 2) == 2*b2 && (batch & 1) == b1 &&
 k == batch@pre-batch &&''')
body=body.replace('  if (batch != 0) {','  if (batch != 0) {\n'+tail)
for arr in ['input_a','input_b']:
 pat=r'(qcpo_vld1_s8\([^;]+, '+arr+r'\))'
 ann=f' /*@ where base={arr}@pre,n=batch@pre+7,idx={arr}-{arr}@pre,L=qs8_rd_values(batch@pre+7,M,{arr}@pre) */'
 body,count=re.subn(pat,lambda m:m[1]+ann,body);assert count==2
body=body.replace('qcpo_vst1_s8(output, &vout01234567)','qcpo_vst1_s8(output, &vout01234567) /*@ where m=batch */')
for op,arg in [('u32','qcpv_h15'),('u16','qcpv_h16'),('s8','vout01234567')]:
 call=f'qcpo_vst1_lane_{op}('+('(void*) ' if op!='s8' else '')+f'output, &{arg}, 0)'
 assert call in body;body=body.replace(call,call)
fn=sig+contract+'\n'+body
def toks(x):return re.findall(r'\w+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*',' ',x,flags=re.S))
assert toks(fn)==toks(low[low.index('void test_neon('):])
head='''typedef signed char int8_t; typedef unsigned char uint8_t;
typedef short int16_t; typedef unsigned short uint16_t; typedef int int32_t; typedef unsigned int uint32_t;
typedef unsigned long long size_t;
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
'''
head+=(P/'proof/frontend/params.h').read_text()+f'\n#include "{L}/neon/neon_contracts.h"\n'
head+='''/*@ Import Coq Require Import Qs8Model.KernelModel Qs8Model.MemoryModel Qs8Model.BorrowWindow Qs8Model.ByteViews Qs8Model.NeonConstants */
/*@ Extern Coq (RDMap :: *) */
/*@ Extern Coq (rd_mem : RDMap -> Assertion) (rd_erase_z : Z -> RDMap -> Z -> RDMap) (rd_window : RDMap -> Z -> Z -> Prop)
 (signed_bytes : list Z -> list Z) (rd_typed : RDMap -> Prop) (qs8_rd_values : Z -> RDMap -> Z -> list Z) (qm_magic : fp32)
 (qs8_neon_list : Z -> Z -> fp32 -> Z -> Z -> Z -> list Z -> list Z -> list Z) */
'''
S=P/'proof/strategies/neon_public';head+=f'/*@ include strategies "{S}/neon_public.strategies" */\n'
(D/'unit.c').write_text(head+fn);(D/'bridge-contract.txt').write_text(contract)
subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(D/'unit.c'),'-o',str(D/'flat.c')],check=True)
status={'partial':True,'passed':False,'whole_kernel_proved':False,'kernel_tokens_unchanged':True,'public_readonly_overlap_supported':True,'contract_text_identical_to_bridge':True,'flat_sha256':hashlib.sha256((D/'flat.c').read_bytes()).hexdigest()}
if a.prepare_only:status.update(rc=3,mode='prepare-only')
else:
 (D/'qcp').mkdir();cmd=['prlimit','--as=17179869184:17179869184','--','timeout',str(a.timeout),str(R/'.local/qcp/env-exec.sh'),'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(D/'flat.c'),'--coq-output-dir='+str(D/'qcp'),'--coq-logic-path=Qs8Neon','-slp',str(S),'neon_public']
 t=time.time();q=subprocess.run(cmd,capture_output=True,timeout=a.timeout+30);(D/'qcp.log').write_bytes(q.stdout+q.stderr);status.update(command=cmd,qcp_rc=q.returncode,seconds=time.time()-t,rc=3 if q.returncode==0 else q.returncode)
(D/'status.json').write_text(json.dumps(status,indent=2));print(json.dumps(status,indent=2));raise SystemExit(status['rc'])
