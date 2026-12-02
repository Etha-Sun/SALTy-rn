"""Fresh native-intrinsic tests and Coq comparison data. No Python numerical oracle."""
import importlib.util,json,random,re
from pathlib import Path
ROOT=Path(__file__).resolve().parent.parent
sp=importlib.util.spec_from_file_location('g174',ROOT/'rvv/gen_v174.py');gen=importlib.util.module_from_spec(sp);sp.loader.exec_module(gen)
OPS=gen.OPS
parse=gen.g['parse_sig'];reginfo=gen.g['reg_info'];isreg=gen.g['is_reg']
NEON=json.loads((ROOT/'neon/neon_ops_v174.json').read_text())
F=[0,0x80000000,0x3f800000,0xbf800000,0x7f800000,0xff800000,0x7fc00000,0x7fc12345,0xffc54321,0x7f800001,0xff812345,0x7fffffff,1,0x80000001,0x007fffff,0x807fffff,0x00800000,0x80800000,0x7f7fffff,0xff7fffff,0x3f7fffff,0x3f800001,0x33800000,0x4b000001]
def pool(ty,w):
 if 'float' in ty:return F
 if 'bool' in ty:return [0,1]
 return [x&((1<<w)-1) for x in [0,1,(1<<w)-1,1<<(w-1),(1<<(w-1))-1,(1<<(w-1))+1,2,127,128,255,256,257,0x01020304]]
def pattern(ty,N,w,k,rng):
 p=pool(ty,w)
 if k<0:return [rng.randrange(1<<w) if 'bool' not in ty else rng.randrange(2) for _ in range(N)]
 return [p[(j+k)%len(p)] for j in range(N)]
def zl(x):return '['+';'.join(map(str,x))+']'
def zz(x):return '['+';'.join(zl(a) for a in x)+']'
def ctype(ty):
 if ty.startswith('vbool'):return 32,'uint32_t','u32m8'
 m=re.match(r'v(int|uint|float)(\d+)(m\d+)_t',ty);w=int(m[2]);return w,('float' if m[1]=='float' else ('int' if m[1]=='int' else 'uint')+str(w)+'_t'),('f' if m[1]=='float' else 'i' if m[1]=='int' else 'u')+str(w)+m[3]
def load(ty,name,N,arr):
 w,ct,suffix=ctype(ty)
 if 'bool' in ty:
  return f'uint32_t {name}_b[{N}]; for(int j=0;j<{N};j++) {name}_b[j]={arr}[j];\n{ty} {name}=__riscv_vmsne_vx_u32m8_b4(__riscv_vle32_v_u32m8({name}_b,{N}),0,{N});'
 # memcpy bit patterns avoids float/int conversions.
 return f'{ct} {name}_b[{N}]; for(int j=0;j<{N};j++) {{uint{w}_t x=(uint{w}_t){arr}[j]; memcpy(&{name}_b[j],&x,{w//8});}}\n{ty} {name}=__riscv_vle{w}_v_{suffix}({name}_b,{N});'
def store(ty,name,N,observe=None):
 obs=str(N) if observe is None else observe
 w,ct,suffix=ctype(ty)
 if 'bool' in ty:
  return f'uint32_t ob[{N}]; __riscv_vse32_v_u32m8(ob,__riscv_vmerge_vxm_u32m8(__riscv_vmv_v_x_u32m8(0,{obs}),1,{name},{obs}),{obs}); for(int j=0;j<{obs};j++) out[j]=ob[j];'
 return f'{ct} ob[{N}]; __riscv_vse{w}_v_{suffix}(ob,{name},{obs}); for(int j=0;j<{obs};j++){{uint{w}_t x;memcpy(&x,&ob[j],{w//8});out[j]=x;}}'
def rv_layout(n,e,v):
 ret,_,ps=parse(e['signature']);dest=ps[0] if ret=='void' and isreg(ps[0]['ctype']) else None
 regs=[p for p in ps[(1 if dest else 0):] if p['ptr'] and isreg(p['ctype'])]
 sh=e['spec']['shape']
 scalars=[p for p in ps if not p['ptr']]
 vl=scalars[-1]['name'] if sh not in ('whole','copy','vget','xs') else None
 scalars=[p for p in scalars if p['name']!=vl]
 N=reginfo(dest['ctype'],v)[2] if dest else reginfo(regs[0]['ctype'],v)[2]
 return ret,ps,dest,regs,scalars,vl,N

def rv_native(v):
 funcs=[]
 for idx,(n,e) in enumerate(OPS.items()):
  ret,ps,dest,regs,scs,vl,N=rv_layout(n,e,v);sh=e['spec']['shape']
  lines=[f'case {idx}: {{']
  if sh in ('map','mulmu','sumred'):lines.append('if(vl==0)break; /* Plain C intrinsic: no defined observable output at vl=0. */')
  for i,p in enumerate(regs):lines.append(load(p['ctype'],f'r{i}',reginfo(p['ctype'],v)[2],f'a[{i}]'))
  for i,p in enumerate(scs):
   if p['ctype']=='float':lines.append(f'uint32_t sb{i}=sc[{i}];float s{i};memcpy(&s{i},&sb{i},4);')
   else:lines.append(f'{p["ctype"]} s{i}=({p["ctype"]})sc[{i}];')
  rd={p['name']:f'r{i}' for i,p in enumerate(regs)};sd={p['name']:f's{i}' for i,p in enumerate(scs)}
  args=[]
  for p in ps[(1 if dest else 0):]:
   if p['name'] in rd:args.append(rd[p['name']])
   elif p['name']==vl:args.append('vl')
   elif p['name'] in sd:args.append(sd[p['name']])
   elif p['ptr']:args.append('memout')
  op='__riscv_'+n.removeprefix('qcp_p_')
  if sh=='store':
   lines+=['int8_t memout[514]; memset(memout,0x5a,sizeof memout);',f'{op}(memout+1, r0, vl);',f'for(int j=0;j<vl;j++) out[j]=(uint8_t)memout[j+1];',f'if((uint8_t)memout[0]!=0x5a || (uint8_t)memout[vl+1]!=0x5a)return 7;']
  elif sh=='xs':lines.append(f'out[0]=(uint32_t){op}('+', '.join(args)+');')
  elif sh=='copy':lines.append(f'{dest["ctype"]} res; {n}(&res,&r0);');lines.append(store(dest['ctype'],'res',N))
  elif sh=='vget':
   lines.append(f'{dest["ctype"]} res; if(s0==0) res={op}(r0,0);else res={op}(r0,1);');lines.append(store(dest['ctype'],'res',N))
  else:
   # Alias-only contracts: repeat the native input in exactly the contracted positions.
   if sh=='mulmu':args=['r0','r1','r1','s0','vl']
   if sh=='wtu':args=['r0','r0','r2','vl']
   lines.append(f'{dest["ctype"]} res={op}('+', '.join(args)+');')
   lines.append(store(dest['ctype'],'res',N,'1' if sh=='sumred' else None if sh in ('wtu','whole') else 'vl'))
  lines.append('break; }');funcs.append('\n'.join(lines))
 return native_prelude('riscv_vector.h',copy=True)+ '\n'.join(funcs)+native_end()
def native_prelude(header,copy=False):
 return f'''#include <{header}>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
'''+('#include "copy_helpers.h"\n' if copy else '')+'''
int main(void){
#if defined(__riscv)
 unsigned long frm; __asm__ volatile("csrr %0, frm":"=r"(frm));if(frm!=0)return 8;
#elif defined(__aarch64__)
 unsigned long fpcr;__asm__ volatile("mrs %0, fpcr":"=r"(fpcr));if(fpcr!=0)return 8;
#endif
unsigned op,vl,nr,ns,nout,sz;unsigned long long x;
uint64_t a[4][1024],sc[5]; uint32_t out[1024];
while(scanf("%u %u %u %u %u",&op,&vl,&nr,&ns,&nout)==5){
 for(unsigned i=0;i<nr;i++){if(scanf("%u",&sz)!=1)return 3;for(unsigned j=0;j<sz;j++){if(scanf("%llu",&x)!=1)return 3;a[i][j]=x;}}
 for(unsigned i=0;i<ns;i++){if(scanf("%llu",&x)!=1)return 3;sc[i]=x;}
 memset(out,0x5a,sizeof out);switch(op){
'''
def native_end():return '\ndefault:return 4;} for(unsigned j=0;j<nout;j++)printf("%u ",out[j]); puts("");}return ferror(stdin)?5:0;}\n'

def rv_cases(v):
 rng=random.Random(174+v);allcases={}
 for idx,(n,e) in enumerate(OPS.items()):
  ret,ps,dest,regs,scs,vl,N=rv_layout(n,e,v);sh=e['spec']['shape']
  cap=reginfo(regs[0]['ctype'],v)[2] if sh=='sumred' else N
  work=[(i,i%len(F)) for i in range(cap+1)] if vl else [(N,i) for i in range(24)]
  work += [(cap,k) for k in range(len(F))]+[(rng.randrange(cap+1) if vl else N,-1) for _ in range(24)]
  cs=[]
  for length,k in work:
   rr=[]
   for ri,p in enumerate(regs):
    w=8 if 'bool' in p['ctype'] else ctype(p['ctype'])[0]
    rr.append(pattern(p['ctype'],reginfo(p['ctype'],v)[2],w,k if k<0 else k+ri*7,rng))
   if sh=='mulmu':rr[2]=rr[1][:]
   if sh=='wtu':rr[1]=rr[0][:]
   ss=[]
   for p in scs:
    if sh=='vget':val=k%2
    elif p['ctype']=='float':val=F[k%len(F)] if k>=0 else rng.getrandbits(32)
    else:
     w=8 if 'char' in p['ctype'] else 32
     val=pool('int',w)[k%len(pool('int',w))] if k>=0 else rng.getrandbits(w)
     if p['ctype'] in ('int','signed char') and val>=1<<(w-1):val-=1<<w
    ss.append(val)
   count=length if vl else N
   if sh in ('sumred','xs'):count=1 if sh=='xs' or length else 0
   if sh in ('copy','whole','vget','wtu'):count=N
   cs.append(dict(op=idx,vl=length,regs=rr,scalars=ss,nout=count))
  if sh=='map' and len(regs)==2 and all('float' in p['ctype'] for p in regs):
   # Every pair of IEEE special values, packed across active lanes.
   pairs=[(a,b) for a in F for b in F]
   for start in range(0,len(pairs),N):
    block=[pairs[(start+j)%len(pairs)] for j in range(N)]
    cs.append(dict(op=idx,vl=N,regs=[[x[0] for x in block],[x[1] for x in block]],scalars=[],nout=N))
  if sh=='mulmu':
   for mask in (0,1):
    for scalar in F:
     a=[F[j%len(F)] for j in range(N)]
     cs.append(dict(op=idx,vl=N,regs=[[mask]*N,a,a[:]],scalars=[scalar],nout=N))
  for c in cs:
   for p,arr in zip(regs,c['regs']):
    w=1 if 'bool' in p['ctype'] else ctype(p['ctype'])[0]
    assert all(0<=x<1<<w for x in arr), (n,p['ctype'])
  allcases[n]=cs
 return allcases

def coq_expr(n,e,v):
 ret,ps,dest,regs,scs,vl,N=rv_layout(n,e,v);s=e['spec'];sh=s['shape'];fn=s.get('fn');rd={p['name']:f'(nth {i} r nil)' for i,p in enumerate(regs)};sd={p['name']:f'(nth {i} sc 0)' for i,p in enumerate(scs)}
 if sh=='map':return fn+' '+' '.join('vl' if 'qcp_'+t==vl else rd.get('qcp_'+t,sd.get('qcp_'+t,str(N))) for t in s['order'])
 if sh=='mulmu':return f'{fn} vl (nth 0 r nil) (nth 1 r nil) (nth 0 sc 0)'
 if sh=='wtu':return f'{fn} vl (nth 0 r nil) (nth 2 r nil)'
 if sh=='vget':return f'{fn} {N} (nth 0 sc 0) (nth 0 r nil)'
 if sh=='whole':return f'{fn} (nth 0 r nil)'
 if sh=='copy':return '(nth 0 r nil)'
 if sh=='store':return f'map u8 ({fn} vl (nth 0 r nil))'
 if sh=='sumred':return f'if vl =? 0 then nil else [{fn} vl (nth 0 r nil) (Znth 0 (nth 1 r nil) 0)]'
 if sh=='xs':return f'[u32 ({fn} (nth 0 r nil))]'
 raise ValueError(n)
def coq_data(n,cases,outs,expr,isa):
 imports='From VektoRvv Require Import RvvModel DiffLib.' if isa=='rvv' else 'From NeonLib Require Import NeonLib.\nFrom VektoRvv Require Import DiffLib.'
 return '''From Coq Require Import ZArith List Bool.
From AUXLib Require Import ListLib.
'''+imports+'''
Import ListNotations. Local Open Scope Z_scope.
Definition cases : list (Z * list (list Z) * list Z * list Z) := [
'''+ ';\n'.join(f'({c["vl"]}, {zz(c["regs"])}, {zl(c["scalars"])}, {zl(o)})' for c,o in zip(cases,outs))+f'''].
Definition chk (c : Z * list (list Z) * list Z * list Z) :=
 let '(vl,r,sc,out) := c in zl_eqb ({expr}) out.
Lemma ok : forallb chk cases = true.
Proof. vm_compute. reflexivity. Qed.
'''
def encode(c):
 vals=[c['op'],c['vl'],len(c['regs']),len(c['scalars']),c['nout']]
 for a in c['regs']:vals += [len(a)]+a
 vals += [s%(1<<64) for s in c['scalars']]
 return ' '.join(map(str,vals))
def neon_native():
 funcs=[]
 for idx,(n,e) in enumerate(NEON.items()):
  ls=[f'case {idx}: {{']
  for i,(ty,w,N) in enumerate(zip(e['src'],e['srcwidths'],e['srclanes'])):
   ct=('int' if ty.startswith('int') else 'uint')+str(w)+'_t'
   ls.append(f'{ct} b{i}[{N}];for(int j=0;j<{N};j++) b{i}[j]=({ct})a[{i}][j]; {ty} r{i}=vld1q_{"s" if ty.startswith("int") else "u"}{w}(b{i});')
  args=','.join(f'r{i}' for i in range(len(e['src'])))
  if 'dest' in e:
   ct=('int' if e['dest'].startswith('int') else 'uint')+str(e['width'])+'_t';k='s' if ct.startswith('int') else 'u';N=e['lanes']
   ls.append(f'{e["dest"]} res={n}({args});{ct} ob[{N}];vst1q_{k}{e["width"]}(ob,res);for(int j=0;j<{N};j++)out[j]=(uint{e["width"]}_t)ob[j];')
  else:ls.append(f'out[0]=(uint32_t){n}({args});')
  ls.append('break;}');funcs.append('\n'.join(ls))
 return native_prelude('arm_neon.h')+'\n'.join(funcs)+native_end()
def neon_cases():
 rng=random.Random(174);d={}
 for idx,(n,e) in enumerate(NEON.items()):
  cs=[]
  for k in list(range(32))+[-1]*128:
   rr=[pattern(ty,N,w,k if k<0 else k+i*7,rng) for i,(ty,w,N) in enumerate(zip(e['src'],e['srcwidths'],e['srclanes']))]
   cs.append(dict(op=idx,vl=0,regs=rr,scalars=[],nout=e.get('lanes',1)))
  d[n]=cs
 return d
