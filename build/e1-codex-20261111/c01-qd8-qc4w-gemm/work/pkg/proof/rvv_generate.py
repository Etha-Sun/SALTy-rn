#!/usr/bin/env python3
"""Generate the actual original RVV body with loop/resource annotations.
Only annotations are inserted; ordinary C tokens remain the pinned lowered body.
"""
import argparse,concurrent.futures,hashlib,json,os,pathlib,re,subprocess,sys
P=pathlib.Path(__file__).resolve().parents[1]
sys.path.insert(0,str(P/'proof/lib'));from layouts import coq_layouts
T='t'
def panel(i):return 'panel_at(Ps,%s)'%(T if i==0 else '('+T+'+1)')
def arrays(i):
 b='(Wbase+(%s+%d)*panel_bytes(K))'%(T,i);p=panel(i)
 return 'IntArray::full(%s,16,sums(%s)) * CharArray::full(%s+64,8*rounded_depth(K),weights(%s)) * FloatArray::full(%s+64+8*rounded_depth(K),16,scales(%s)) * FloatArray::full(%s+128+8*rounded_depth(K),16,biases(%s))'%(b,p,b,p,b,p,b,p)
def params():
 return '''store(&(params->scalar.min),float,lo) * store(&(params->scalar.max),float,hi) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,zero_point),int,zp) *
 store(field_addr(pointer_offset(quantization_params,0,struct xnn_qd8_quantization_params),xnn_qd8_quantization_params,inv_scale),float,inv)'''
def ref():return 'reference_values(K,N,zp,A,Ps,inv,lo,hi)'
def out():return 'output_ref(cb,output_extent(N,S),written_prefix(%s,N,S,%s,O0))'%(T,ref())
def locals_():return 'store(&inv_scale0,float,inv) * store(&min_val,float,lo) * store(&max_val,float,hi)'
def common():
 return 't==tile_done(N,nc) && a_stride==AS && cm_stride==CM && a==ab && c==cb && params==pa && pa==params@pre && quantization_params==qa && qa==quantization_params@pre && mr==1 && cn_stride==S && 0<=S && S<=18446744073709551615 && kc==rounded_depth(K) && bytes_per_tile==panel_bytes(K) && zp0==zp && c017b(K,zp,A,Ps,inv,lo,hi) && domain(mr,N,K,Ps,S) && capacity(N,K,S,ab,Wbase,cb) && 0<=nc && nc<=N && tile_progress_ok(N,nc) && a0==ab'
def outer(main):
 pure=common()+' && w==Wbase+'+T+'*panel_bytes(K) && c0==Cend && pointer_state_ok(nc,Cend,cb,'+T+',S)'
 if main:pure+=' && (N-nc)%32==0'
 return '/*@ Inv Assert exists (t:Z) (Cend:Z), '+pure+' && CharArray::full(ab,a_extent(K),A) * packed(K,Wbase,Ps) * '+out()+' * '+params()+' * '+locals_()+' */\n'
def open_tiles(main):
 frame='packed_frame2' if main else 'packed_frame';num=2 if main else 1
 bs=['block(K,Wbase+(%s+%d)*panel_bytes(K),%s)'%(T,i,panel(i)) for i in range(num)]
 s='/*@ 0<=t && t+%d<=Zlength(Ps) && packed(K,Wbase,Ps) which implies '%num+frame+'(K,Wbase,Ps,'+T+') * '+' * '.join(bs)+' */\n'
 for i in range(num):
  # At the insertion point both base pointers have been declared.
  s+='/*@ '+bs[i]+' which implies '+arrays(i)+' */\n'
 return s

def inner(main,n):
 count=2 if main else 1;pure=common()+' && 0<nc && 0<=k && k<=kc && k%2==0 && 0<vl && vl<=16 && vl<=nc'
 pure+=' && ak==ab+k && c0==cb+t*S && w==Wbase+t*panel_bytes(K)'
 pure+=(' && nc>=32 && vl==16 && (N-nc)%32==0' if main else ' && vl==min_vf(16,nc)')
 for i in range(count):
  base='w%d_base'%i;w='w%d_w'%i
  pure+=' && '+base+'==Wbase+('+T+'+%d)*panel_bytes(K)'%i
  pure+=' && '+w+'=='+base+'+64+weight_cursor(kc,k)'
 ex=['(d:Z)'];pure+=' && d==k';heaps=[]
 for i in range(count):
  for label in ['TA','TW','KS']:ex.append('(%s%d:list Z)'%(label,i))
  a='vacc%d'%i if main else 'vacc';b='wb%d'%i if main else 'wb';tmp='qcpv_t%d'%(i+1) if main else 'qcpv_t19'
  pure+=' && Zlength(TA%d)==%d-vl && Zlength(TW%d)==%d-vl'%(i,n,i,n)
  heaps+=['UIntArray::full(%s.s,%d,app(vacc_model(k,vl,%s,zp,A),TA%d))'%(a,n,panel(i),i),
          'UCharArray::full(%s.s,%d,app(wb_model(K,k,vl,%s),TW%d))'%(b,n,panel(i),i),
          'UIntArray::full(%s.s,%d,KS%d)'%(tmp,n,i)]
 frame='packed_frame2' if main else 'packed_frame'
 heaps+=['CharArray::full(ab,a_extent(K),A)',frame+'(K,Wbase,Ps,'+T+')',out(),params(),locals_()]
 heaps += [arrays(i) for i in range(count)]
 return '/*@ Inv Assert exists '+ ' '.join(ex)+', '+pure+' && '+' * '.join(heaps)+' */\n'

def one(v,rd,lib,root):
 d=rd/str(v);d.mkdir();(d/'out').mkdir();n=v//8
 text=(P/'proof/lowered/rvv/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.lowered.c').read_text()
 text=text[text.index('void test_rvv('):];original=text
 spec=(P/'spec.c').read_text();m=re.search(r'void test_rvv\(.*?\)\s*(/\*@.*?\*/);',spec,re.S);assert m
 contract=m[1];brace=text.index('{');text=text[:brace]+contract+'\n'+text[brace:]
 text=text.replace('{', '{\n /*@ emp which implies vsl_ok(%d,min_vf(%d)) && emp */\n'%(n,n),1)
 text=text.replace('  while (nc >= 32)',outer(True)+'  while (nc >= 32)',1)
 text=text.replace('  while (nc > 0)',outer(False)+'  while (nc > 0)',1)
 text=text.replace('    for (size_t k = 0; k < kc; k += 2)',inner(True,n)+'    for (size_t k = 0; k < kc; k += 2)',1)
 pos=text.index('  while (nc > 0)');head,tail=text[:pos],text[pos:]
 tail=tail.replace('    for (size_t k = 0; k < kc; k += 2)',inner(False,n)+'    for (size_t k = 0; k < kc; k += 2)',1)
 text=head+tail
 # Before the first memory intrinsic, expose the original packed panels.
 text=text.replace('    // Initial k-sums',open_tiles(True)+'    // Initial k-sums',1)
 pos=text.index('  while (nc > 0)');head,tail=text[:pos],text[pos:]
 # Original ordinary C tokens are preserved.
 # The cleanup uses w_base; resource annotations use the same address under its actual name.
 tail=tail.replace('    vint32m4_t vacc;',open_tiles(False).replace('w0_base','w_base')+'    vint32m4_t vacc;',1)
 tail=tail.replace(inner(False,n),inner(False,n).replace('w0_base','w_base').replace('w0_w','w_w'))
 text=head+tail
 text=text.replace('while (nc >= 32) {','while (nc >= 32) {\n /*@ Given t */',1)
 text=text.replace('while (nc > 0) {','while (nc > 0) {\n /*@ Given t */',1)
 # Expose precisely the two scalar input bytes; retain the rest as segments.
 inp='Zlength(A)==a_extent(K) && 0<=d && d+2<=a_extent(K) && ak==ab+d && CharArray::full(ab,a_extent(K),A)'
 cells='Zlength(A)==a_extent(K) && 0<=d && d+2<=a_extent(K) && ak==ab+d && CharArray::full(ab,d,sublist(0,d,A)) * store(pointer_offset(ak,0,signed char),signed char,Znth(d,A,0)) * store(pointer_offset(ak,1,signed char),signed char,Znth(d+1,A,0)) * CharArray::full(ab+d+2,a_extent(K)-d-2,sublist(d+2,a_extent(K),A))'
 text=text.replace('      const int8_t a_v0 = ak[0];','      /*@ Given d */\n      /*@ '+inp+' which implies '+cells+' */\n      const int8_t a_v0 = ak[0];')
 text=text.replace('      ak += 2;','      /*@ '+cells+' which implies '+inp+' */\n      ak += 2;')
 # Open each actual output window, store a canonical reference list, and close it.
 # The store's explicit V witness emits equality VCs against the real vector expression.
 for reg,tmp,mark,tail in [('vout0','qcpv_t17','finish0','Tail0'),('vout1','qcpv_t18','finish1','Tail1'),('vout','qcpv_t29','finishc','TailC')]:
  line='qcp_p_vfmin_vf_f32m4(&%s, &%s, max_val, vl);'%(reg,tmp)
  assert text.count(line)==1
  text=text.replace(line,line[:-1]+' /*@ where @mark %s */;\n /*@ Given %s from T of %s */'%(mark,tail,mark))
 def window(m):
  ptr,reg=m.group(1),m.group(2)
  ix=1 if reg=='vout1' else 0;tile='(t+1)' if ix else 't';nexttile='(t+2)' if ix else '(t+1)'
  tail={'vout0':'Tail0','vout1':'Tail1','vout':'TailC'}[reg];oc='Old'+reg
  extent='output_extent(N,S)';off='('+tile+'*cell_stride(S))'
  pref='written_prefix('+tile+',N,S,'+ref()+',O0)'
  newpref='written_prefix('+nexttile+',N,S,'+ref()+',O0)'
  vec='app(reference_bits(vl,K,N,'+tile+',zp,A,Ps,inv,lo,hi),'+tail+')'
  bounds='0<vl && 0<='+off+' && '+off+'+vl<='+extent+' && '+ptr+'==cb+4*'+off
  fr='output_frame(cb,'+extent+','+off+',vl,'+oc+')'
  # Keep live C permissions on both sides of the cut.
  pre='/*@ '+bounds+' && output_ref(cb,'+extent+','+pref+') which implies exists ('+oc+':list (option fp32)), '+bounds+' && output_related('+oc+','+pref+') && '+fr+' * FloatArray::undef_full('+ptr+',vl) */\n'
  pre+='/*@ Given '+oc+' */\n'
  call='qcp_p_vse32_v_f32m4('+ptr+', &'+reg+', vl) /*@ where V='+vec+' */;\n'
  facts=bounds+' && tile_width_ok(N,'+tile+',vl) && 0<N && output_related('+oc+','+pref+')'
  post='/*@ '+facts+' && '+fr+' * FloatArray::full('+ptr+',vl,rv_vse_f32_list(vl,'+vec+')) which implies '+bounds+' && output_ref(cb,'+extent+','+newpref+') */'
  return pre+call+post
 text=re.sub(r'qcp_p_vse32_v_f32m4\((c[01]), &(vout[01]?), vl\);',window,text)
 # Reassemble all original packed-panel resources before advancing the tile pointers.
 for main in [True,False]:
  num=2 if main else 1;fr='packed_frame2' if main else 'packed_frame'
  close=''
  for i in range(num):
   b='(Wbase+(t+%d)*panel_bytes(K))'%i
   close+='/*@ '+arrays(i)+' which implies block(K,'+b+','+panel(i)+') */\n'
  blocks=' * '.join('block(K,Wbase+(t+%d)*panel_bytes(K),%s)'%(i,panel(i)) for i in range(num))
  close+='/*@ 0<=t && t+%d<=Zlength(Ps) && '%num+fr+'(K,Wbase,Ps,t) * '+blocks+' which implies packed(K,Wbase,Ps) */\n'
  anchor='    // Update pointers for the next pair of tiles' if main else '    c0 = (float*)((uintptr_t)c0 + cn_stride);'
  text=text.replace(anchor,close+anchor,1)
 # Pin the existing library load witnesses to the exposed original arrays.
 def load_witness(m):
  call,kind,ptr=m.group(1),m.group(2),m.group(3)
  idx=1 if 'w1_' in ptr else 0
  b='(Wbase+(t+%d)*panel_bytes(K))'%idx
  p=panel(idx)
  if kind=='i32m4': n0='16'; L='sums(%s)'%p
  elif kind=='i8m1': b+=' +64';n0='8*rounded_depth(K)';L='weights(%s)'%p
  else:
   bias='+ 16' in ptr
   b+=('+128' if bias else '+64')+'+8*rounded_depth(K)'
   n0='16';L=('biases' if bias else 'scales')+'(%s)'%p
  return call+' /*@ where b='+b+', n='+n0+', L='+L+' */;'
 text=re.sub(r'(qcp_p_vle(?:32|8)_v_(i32m4|i8m1|f32m4)\([^;]+?, ([^,]+), vl\));',load_witness,text)
 # Instantiate the library's permitted vsetvl function; every requested AVL is <=16.
 text=re.sub(r'(size_t vl = __riscv_vsetvl_e32m4\([^;]+)(;)',r'\1 /*@ where vf=min_vf(%d) */\2'%n,text)
 def tokens(s):
  s=re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
  return re.findall(r'[A-Za-z_][A-Za-z_0-9]*|0[xX][0-9a-fA-F]+|[0-9]+|[^\s]',s)
 assert tokens(original)==tokens(text),'ordinary C token mismatch'
 (d/'tokens.json').write_text(json.dumps(dict(equal=True,count=len(tokens(text)),original_sha256=hashlib.sha256(original.encode()).hexdigest()),indent=2)+'\n')
 hdr=(lib/f'rvv/rvv_contracts_vlen{v}.h').read_text()
 model=coq_layouts(hdr)+'\nRequire Export VectorModel.\n';(d/'out/Model.v').write_text(model)
 unit='/*@ Import Coq Require Import Qd8Rvv%d.Model */\n'%v+hdr+'\n/*@ Import Coq Require Import NeonLib.NeonLib */\n/*@ Extern Coq (some_all : {A} -> list A -> list (option A)) */\n#include "'+str(P/'proof/c/model.h')+'"\n'+'''typedef unsigned long long uintptr_t;
#define XNN_OOB_READS
#define NULL 0
void qcp_assert(int c) /*@ Require c!=0 && emp Ensure emp */;
#define assert(x) qcp_assert(x)
/*@ include strategies "repair_array.strategies" */
'''+text
 (d/'unit.c').write_text(unit)
 pp=['gcc','-E','-P','-CC','-nostdinc',d/'unit.c','-o',d/'unit.i'];p=subprocess.run(list(map(str,pp)),capture_output=True,timeout=60);(d/'pp.log').write_bytes(p.stdout+p.stderr);assert p.returncode==0
 cmd=['prlimit','--as=34359738368','--',root/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'unit.i'),'--coq-output-dir='+str(d/'out'),'--coq-logic-path=Qd8Rvv%d'%v,'-slp',P/'proof/c/Arrays','Qd8ArrayMatch']
 cmd=list(map(str,cmd));r=subprocess.run(cmd,capture_output=True,timeout=600,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(root)));(d/'qcp.log').write_bytes(r.stdout+r.stderr)
 return dict(vlen=v,argv=cmd,rc=r.returncode)
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=pathlib.Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512]);a=ap.parse_args();assert a.jobs==32
 rd=a.run_dir.resolve();rd.mkdir(parents=True);l=json.loads((P/'ledger.json').read_text());lib=pathlib.Path(l['library']['path']);root=pathlib.Path(l['tools']['repo_root'])
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,scope='whole original RVV VC generation; not checked proof',passed=False,pins={str(f.relative_to(P)):hashlib.sha256(f.read_bytes()).hexdigest() for f in [P/'spec.c',P/'proof/rvv_generate.py',P/'proof/c/model.h',P/'proof/lowered/rvv/qd8-f32-qc4w-gemm-minmax.Bopt-rvv.lowered.c']})
 try:
  with concurrent.futures.ThreadPoolExecutor(max_workers=32) as ex:st['commands']=list(ex.map(lambda v:one(v,rd,lib,root),[a.vlen] if a.vlen else [128,256,512]))
  st['passed']=all(r['rc']==0 for r in st['commands']);print(st['commands'])
 finally:(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return 0 if st['passed'] else 1
if __name__=='__main__':sys.exit(main())
