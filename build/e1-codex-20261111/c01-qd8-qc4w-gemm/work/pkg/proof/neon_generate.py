#!/usr/bin/env python3
"""Generate unchanged normalized NEON C with unified contracts and loop frames."""
import argparse,hashlib,json,os,pathlib,re,subprocess,sys,time,types
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'));from layouts import coq_layouts
GROUPS=['0123','4567','89AB','CDEF']
def qfield(name):return 'field_addr(pointer_offset(qa,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,'+name+')'
def params():return 'store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) * IntArray::full('+qfield('zero_point')+',1,one_z(zp)) * FloatArray::full('+qfield('inv_scale')+',1,one_f(inv))'
def inputs():return 'CharArray::full(ab,a_extent(K),A)'
def mask():return 'UCharArray::full(vmask.s,8,n_vmov_n_s8(-16))'
def ref():return 'reference_values(K,N,zp,A,Ps,inv,lo,hi)'
def output():return 'output_ref(cb,output_extent(N,S),written_prefix(t,N,S,'+ref()+',O0))'
def common():return 'mr==1 && a==ab && c==cb && params==pa && pa==params@pre && quantization_params==qa && qa==quantization_params@pre && pa!=0 && qa!=0 && a_stride==AS && cm_stride==CM && cn_stride==S && 0<=S && S<=18446744073709551615 && kc==rounded_depth(K) && sizeof(int8_t)==1 && sizeof(int32_t)==4 && sizeof(float)==4 && domain(mr,N,K,Ps,S) && capacity(N,K,S,ab,Wbase,cb) && 0<=nc && nc<=N && tile_progress_ok(N,nc) && t==tile_done(N,nc)'
def outer(initial=False):
 pure=common()+' && w==Wbase+t*panel_bytes(K) && c0==Cend && a0==Aend && pointer_state_ok(nc,Cend,cb,t,S) && pointer_state_ok(nc,Aend,ab,0,0)'
 if initial:pure+=' && 0<nc'
 kind='Assert' if initial else 'Inv Assert'
 return '/*@ '+kind+' exists (t:Z) (Cend:Z) (Aend:Z), '+pure+' && '+inputs()+' * packed(K,Wbase,Ps) * '+output()+' * '+params()+' * '+mask()+' */\n'
def panel():return 'panel_at(Ps,t)'
def arrays():
 b='(Wbase+t*panel_bytes(K))';p=panel()
 return 'IntArray::full('+b+',16,sums('+p+')) * CharArray::full('+b+'+64,8*rounded_depth(K),weights('+p+')) * FloatArray::full('+b+'+64+8*rounded_depth(K),16,scales('+p+')) * FloatArray::full('+b+'+128+8*rounded_depth(K),16,biases('+p+'))'
def inner():
 ex=['(d:Z)']+['(KS%d:list Z)'%i for i in range(4)]
 pure=common()+' && 0<nc && 0<=k && k<=kc && k%2==0 && d==rounded_depth(K)-k && d%8==0 && a0==ab+d && w==Wbase+t*panel_bytes(K)+64+8*d && c0==cb+t*S'
 hs=[inputs(),'packed_frame(K,Wbase,Ps,t)',arrays(),output(),params(),mask(),'UIntArray::full(vzp0.s,4,n_vld1q_dup_s32(one_z(zp)))']
 for i,g in enumerate(GROUPS):hs+=['UIntArray::full(vksum'+g+'.s,4,KS%d)'%i,'UIntArray::full(vacc0x'+g+'.s,4,neon_acc_group(d,%d,'%i+panel()+',zp,A))']
 return '/*@ Inv Assert exists '+' '.join(ex)+', '+pure+' && '+' * '.join(hs)+' */\n'
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);a=ap.parse_args();assert a.jobs==32
 rd=a.run_dir.resolve();rd.mkdir(parents=True);(rd/'out').mkdir();l=json.loads((P/'ledger.json').read_text());root=pathlib.Path(l['tools']['repo_root']);lib=pathlib.Path(l['library']['path'])
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,scope='actual unchanged NEON generation; not a body proof',passed=False,commands=[],pins={str(f.relative_to(P)):hashlib.sha256(f.read_bytes()).hexdigest() for f in [P/'spec.c',pathlib.Path(__file__),P/'proof/lib/layouts.py',P/'proof/c/model.h',P/'proof/c/neon_model.h',P/'proof/c/Arrays/repair_array.strategies',P/'proof/c/Arrays/repair_array_def.h',P/'proof/lowered/neon/unit.normalized.c']})
 (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 src=P/'proof/lowered/neon/unit.normalized.c';text=src.read_text();text=text[text.index('void test_neon('):];original=text
 spec=(P/'spec.c').read_text();m=re.search(r'void test_neon\(.*?\)\s*(/\*@.*?\*/);',spec,re.S);assert m
 brace=text.index('{');text=text[:brace]+m[1]+'\n'+text[brace:]
 text=text.replace('  qcp_assert(kc % sizeof(int8_t) == 0);','  /*@ kc==kc && emp which implies kc==kc && sizeof(int8_t)==1 && sizeof(int32_t)==4 && sizeof(float)==4 && kc%sizeof(int8_t)==0 && emp */\n  qcp_assert(kc % sizeof(int8_t) == 0);',1)
 conv=''
 for name,ty,val,fn,arr in [('zero_point','int','zp','one_z','IntArray'),('inv_scale','float','inv','one_f','FloatArray')]:
  b=qfield(name);conv+='/*@ store('+b+','+ty+','+val+') which implies '+arr+'::full('+b+',1,'+fn+'('+val+')) */\n'
 text=text.replace('  do {',conv+outer(True)+'  do {\n'+outer(True)+' /*@ Given t */',1)
 expose='/*@ 0<=t && t+1<=Zlength(Ps) && packed(K,Wbase,Ps) which implies packed_frame(K,Wbase,Ps,t) * block(K,Wbase+t*panel_bytes(K),'+panel()+') */\n'
 expose+='/*@ block(K,Wbase+t*panel_bytes(K),'+panel()+') which implies '+arrays()+' */\n'
 text=text.replace('    int32x4_t vksum0123;',expose+'    int32x4_t vksum0123;',1)
 text=text.replace('    while (k >= 8 * sizeof(int8_t))',inner()+'    while (k >= 8 * sizeof(int8_t))',1)
 text=text.replace('    while (k >= 8 * sizeof(int8_t)) {','    while (k >= 8 * sizeof(int8_t)) {\n /*@ Given d */',1)
 # The while exit still has its existential depth witness; expose it for tail-load annotations.
 text=text.replace('    if (k != 0)', '    /*@ Given d */\n    /*@ d==rounded_depth(K)-k && 0<=k && k<8 && k%2==0 && emp which implies exists (Rem:Z), k==Rem && d==rounded_depth(K)-Rem && 0<=Rem && Rem<8 && Rem%2==0 && emp */\n    /*@ Given Rem */\n    /*@ 0<=Rem && Rem<8 && Rem%2==0 && emp which implies ((Rem==0 && emp) || (Rem==2 && emp) || (Rem==4 && emp) || (Rem==6 && emp)) */\n    if (k != 0)',1)
 # Join the even-depth tail cases at a checked integer phase assertion.
 phase_pure=common()+' && k==Rem && 0<nc && a0==ab+rounded_depth(K) && w==Wbase+t*panel_bytes(K)+64+8*rounded_depth(K) && c0==cb+t*S'
 phase_heap=[inputs(),'packed_frame(K,Wbase,Ps,t)',arrays(),output(),params(),mask()]
 for i,g in enumerate(GROUPS):phase_heap+=['UIntArray::full(vacc0x'+g+'.s,4,neon_acc_group(rounded_depth(K),%d,'%i+panel()+',zp,A))','UIntArray::full(vksum'+g+'.s,4,KS%d)'%i]
 phase_heap+=['UIntArray::full(vzp0.s,4,n_vld1q_dup_s32(one_z(zp)))']
 phase='/*@ Assert exists '+' '.join('(KS%d:list Z)'%i for i in range(4))+', '+phase_pure+' && '+' * '.join(phase_heap)+' */\n'
 text=text.replace('    int32x4_t qcpv_h1;',phase+'    int32x4_t qcpv_h1;',1)
 # Explicit witnesses for original memory loads, using the existing canonical contracts.
 sum_i=scale_i=bias_i=weight_i=0;in_loop=True
 def witness(m):
  nonlocal sum_i,scale_i,bias_i,weight_i,in_loop
  call,kind,dst,ptr=m.group(1),m.group(2),m.group(3),m.group(4)
  b='(Wbase+t*panel_bytes(K))';p=panel()
  if kind=='vld1q_s32':idx=str(4*sum_i);sum_i+=1;n='16';L='sums('+p+')'
  elif kind=='vld1q_dup_s32':b=qfield('zero_point');idx='0';n='1';L='one_z(zp)'
  elif kind=='vld1q_dup_f32':b=qfield('inv_scale');idx='0';n='1';L='one_f(inv)'
  elif kind=='vld1_s8' and dst=='va0':b='ab';idx='d';n='a_extent(K)';L='A'
  elif kind=='vld1_s8':
   if weight_i==8:weight_i=0;in_loop=False
   b+='+64';idx='8*d+%d'%(8*weight_i);weight_i+=1;n='8*rounded_depth(K)';L='weights('+p+')'
  elif 'vfilter_output_scale' in dst:b+='+64+8*rounded_depth(K)';idx=str(4*scale_i);scale_i+=1;n='16';L='scales('+p+')'
  else:b+='+128+8*rounded_depth(K)';idx=str(4*bias_i);bias_i+=1;n='16';L='biases('+p+')'
  return call+' /*@ where base='+b+', n='+n+', idx='+idx+(', S=some_all('+L+')' if kind=='vld1q_f32' else ', L='+L)+' */;'
 text=re.sub(r'(qcpo_(vld1q_dup_s32|vld1q_dup_f32|vld1q_s32|vld1_s8|vld1q_f32)\(&([A-Za-z_0-9]+), ([^;]+)\));',witness,text)
 # One output window is opened; sequential stores preserve every written fragment for the loop VC.
 extent='output_extent(N,S)';off='t*cell_stride(S)'
 def open_window(r,ptr):
  bounds='0<'+r+' && 0<='+off+' && '+off+'+'+r+'<='+extent+' && c0==Out && Out==cb+4*('+off+')'
  return '/*@ '+bounds+' && '+output()+' which implies exists (Old:list (option fp32)), '+bounds+' && output_related(Old,written_prefix(t,N,S,'+ref()+',O0)) && output_frame(cb,'+extent+','+off+','+r+',Old) * FloatArray::undef_full('+ptr+','+r+') */\n'
 freeze='/*@ c0==cb+t*S && nc==N-16*t && 0<nc && emp which implies exists (Out:Z) (Cols:Z), c0==Out && nc==Cols && Out==cb+t*S && Cols==N-16*t && 0<Cols && emp */\n/*@ Given Out Cols */\n'
 text=text.replace('    if (nc >= 16) {',freeze+'    if (nc >= 16) {\n'+open_window('16','pointer_offset(Out,0,float)'),1)
 text=text.replace('    } else {\n      if (nc & 8)', '    } else {\n'+open_window('Cols','Out')+'      if (nc & 8)',1)
 # Finite bit cases preserve Cols; no self-referential tail-function equality.
 tail_width={8:'Cols',4:'(Cols-(Cols & 8))',2:'(Cols-(Cols & 8)-(Cols & 4))',1:'(Cols-(Cols & 8)-(Cols & 4)-(Cols & 2))'}
 for bit in [8,4,2,1]:
  width=tail_width[bit]
  cut='/*@ 0<=Cols && Cols<16 && emp which implies (((Cols & %d)==0 && 0<=%s && %s<%d && emp) || ((Cols & %d)==%d && %d<=%s && %s<%d && emp)) */\n'%(bit,width,width,bit,bit,bit,bit,width,width,2*bit)
  text=text.replace('      if (nc & %d)'%bit,cut+'      if (nc & %d)'%bit,1)
 # Store sizes are exact original widths; no numerical witness is asserted here.
 full_count=0;tail_count=0;full=True
 def store(m):
  nonlocal full_count,tail_count,full
  call,kind=m.group(1),m.group(2)
  extra=''
  if full_count<4:
   i=full_count;sz=str(16-4*i);full_count+=1
   if i<3:
    count=str(12-4*i)
    extra='' # Address merging is supplied by the checked package strategy.
  else:
   sizes=['Cols','Cols-4',tail_width[4],tail_width[2],tail_width[1]];sz=sizes[tail_count];tail_count+=1
  return call+' /*@ where m='+sz+' */;'+extra
 text=re.sub(r'(qcpo_(vst1q_f32|vst1_f32|vst1_lane_f32)\([^;]+\));',store,text)
 text=text.replace('  } while (nc != 0);','  }\n'+outer(False)+' while (nc != 0);',1)
 restore=''
 for name,ty,val,fn,arr in [('zero_point','int','zp','one_z','IntArray'),('inv_scale','float','inv','one_f','FloatArray')]:
  b=qfield(name);restore+='/*@ '+arr+'::full('+b+',1,'+fn+'('+val+')) which implies store('+b+','+ty+','+val+') */\n'
 pos=text.rfind('}');text=text[:pos]+restore+text[pos:]
 def tokens(s):return re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[^\s]',re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S))
 assert tokens(original)==tokens(text),'ordinary NEON body tokens changed'
 (rd/'tokens.json').write_text(json.dumps(dict(equal=True,count=len(tokens(text)),original_sha256=hashlib.sha256(original.encode()).hexdigest()),indent=2)+'\n')
 hdr=(lib/'neon/neon_contracts.h').read_text();types=(lib/'neon/neon_types.h').read_text();(rd/'out/Model.v').write_text(coq_layouts(types)+'\nRequire Export KernelNeon.\n')
 math=(root/'benchmark/XNNPACK/src/xnnpack/math.h').read_text();helper_start=math.index('XNN_INLINE static bool is_po2(');en=math.index('XNN_INLINE static size_t mod_po2(',helper_start);helpers=math[helper_start:en]
 cs={'is_po2':'/*@ Require n==2 && emp Ensure __return==1 && emp */','round_down_po2':'/*@ Require q==2 && 0<=n && n<=18446744073709551615 && emp Ensure __return==Z::land(n@pre,18446744073709551614) && emp */','round_up_po2':'/*@ Require q==2 && 0<=n && n<=18446744073709551613 && emp Ensure __return==Z::land(n@pre+1,18446744073709551614) && emp */'}
 for name,c in cs.items():helpers=re.sub(r'('+name+r'\([^)]*\))\s*\{',lambda m:m[1]+'\n'+c+'\n{',helpers,count=1)
 pre='typedef unsigned long long size_t;\ntypedef unsigned long long uintptr_t;\ntypedef signed char int8_t; typedef unsigned char uint8_t;\ntypedef short int16_t; typedef unsigned short uint16_t;\ntypedef int int32_t; typedef unsigned int uint32_t;\ntypedef long long int64_t; typedef unsigned long long uint64_t;\ntypedef _Bool bool;\n#define NULL 0\n#define XNN_INLINE inline\nvoid qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;\n#define assert(x) qcp_assert(x)\n/*@ Extern Coq (Z::land : Z -> Z -> Z) */\n'
 unit='/*@ Import Coq Require Import Qd8Neon.Model */\n'+pre+hdr+'\n#include "'+str(P/'proof/c/neon_model.h')+'"\n/*@ include strategies "repair_array.strategies" */\n'+helpers+'\n'+text
 (rd/'unit.c').write_text(unit);pp=['gcc','-E','-P','-CC','-nostdinc','-I',str(lib/'neon'),rd/'unit.c','-o',rd/'unit.i'];rp=subprocess.run(list(map(str,pp)),capture_output=True,timeout=60);(rd/'pp.log').write_bytes(rp.stdout+rp.stderr);assert rp.returncode==0
 cmd=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'unit.i'),'--coq-output-dir='+str(rd/'out'),'--coq-logic-path=Qd8Neon','-slp',P/'proof/c/Arrays','Qd8ArrayMatch'];cmd=list(map(str,cmd));start=time.monotonic()
 try:rp=subprocess.run(cmd,capture_output=True,timeout=600,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(root)))
 except subprocess.TimeoutExpired as e:rp=types.SimpleNamespace(returncode=124,stdout=e.stdout or b'',stderr=(e.stderr or b'')+b'\nTIMEOUT\n')
 (rd/'qcp.log').write_bytes(rp.stdout+rp.stderr);(rd/'qcp.rc').write_text(str(rp.returncode)+'\n')
 st['passed']=rp.returncode==0;st['commands']=[dict(argv=list(map(str,pp)),rc=0),dict(argv=cmd,rc=rp.returncode,elapsed=time.monotonic()-start)]
 (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n');print('NEON generation rc',rp.returncode);return rp.returncode
if __name__=='__main__':sys.exit(main())
