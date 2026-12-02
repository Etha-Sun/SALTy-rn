#!/usr/bin/env python3
"""Exact all-MR product caller over checked ABI proxies of native GEMM traces."""
from pathlib import Path
import argparse,json,re,hashlib,subprocess,struct,time,sys
P=Path(__file__).resolve().parents[2];ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--native-dir',type=Path,required=True);a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);N=a.native_dir.resolve();NS=json.load(open(N/'status.json'));assert NS['rc']==0 and NS['passed'];B=P/'proof/msg47/public';U=json.load(open(B/'units.json'));sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def function(s,n):
 m=re.search(r'\b(?:void|int) '+n+r'\s*\(',s);assert m;i=m.start();k=s.index('{',s.index('*/',s.index('/*@ With',i))+2);depth=0
 for j in range(k,len(s)):
  if s[j]=='{':depth+=1
  elif s[j]=='}':
   depth-=1
   if not depth:return s[i:j+1]
 raise AssertionError(n)
read=lambda n:(B/U[n]['source']).read_text();pair=function(read('pair128'),'equivalent_gemm');helper=function(read('pair128'),'observe_pointer');comp=function((P/'proof/gemm-public-components-msg42/comparator/comparator.c').read_text(),'compare_igemm');tokens=lambda t:re.sub(r'\s+',' ',re.sub(r'/\*.*?\*/','',t,flags=re.S)).strip()
for v in [256,512]:assert tokens(function(read('pair'+str(v)),'equivalent_gemm'))==tokens(pair)
sig=pair[:pair.index('/*@ With')];proxy=sig.replace('int equivalent_gemm','void public_neon_gemm').replace('float *c_neon, float *c_rvv,','float *c,');assert not re.search(r'\bc_(?:neon|rvv)\b',proxy)
pre='''#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct xnn_f32_minmax_params {struct {float min,max;}scalar;};
static float *sample_a,*sample_b,*expected_a,*expected_w,*expected_ca,*expected_cb;
static struct xnn_f32_minmax_params *expected_params;
static size_t expected_mr,expected_n,expected_k,expected_off,expected_row;
static unsigned calls_a,calls_b;
'''
check='''if(mr!=expected_mr||nc!=expected_n||kc!=4*expected_k||a!=expected_a||a_stride!=4*(expected_k+expected_off)||w!=expected_w||c!=DEST||cm_stride!=4*expected_row||cn_stride!=32||params!=expected_params)exit(4);
for(size_t m=0;m<mr;m++)memcpy(c+m*expected_row,SAMPLE+m*nc,4*nc);CALLS++;
'''
src=pre+proxy+'{'+check.replace('DEST','expected_ca').replace('SAMPLE','sample_a').replace('CALLS','calls_a')+'}\n'+proxy.replace('public_neon_gemm','public_rvv_gemm')+'{'+check.replace('DEST','expected_cb').replace('SAMPLE','sample_b').replace('CALLS','calls_b')+'}\n'+helper+'\n'+comp+'\n'+pair+r'''
static void read_exact(FILE*f,void*p,size_t n){if(fread(p,1,n,f)!=n)exit(2);}
int main(int argc,char**argv){if(argc!=3||sizeof(void*)!=8)return 2;
FILE*fi=fopen(argv[1],"rb"),*fo=fopen(argv[2],"rb");if(!fi||!fo)return 2;
uint32_t count;read_exact(fi,&count,4);
for(uint32_t idx=0;idx<count;idx++){
 uint32_t h[10];read_exact(fi,h,sizeof(h));size_t mr=h[0],n=h[1],k=h[2],e=h[3],off=h[4];
 if(mr<1||mr>4||!n||!k||e!=1||h[5]!=8||h[6]!=8)return 2;
 size_t an=4*(k+off),wn=((n+7)/8)*8*(1+k),zn=k+off,row=((n+7)/8)*8+h[7];
 float*a=malloc(an*4),*w=malloc(wn*4),*z=malloc(zn*4),*ca=malloc(mr*row*4),*cb=malloc(mr*row*4);uint32_t pad;
 sample_a=malloc(mr*n*4);sample_b=malloc(mr*n*4);if(!a||!w||!z||!ca||!cb||!sample_a||!sample_b)return 2;
 read_exact(fi,a,an*4);read_exact(fi,z,zn*4);read_exact(fi,w,wn*4);read_exact(fi,&pad,4);
 read_exact(fo,sample_a,mr*n*4);read_exact(fo,sample_b,mr*n*4);
 struct xnn_f32_minmax_params params;memcpy(&params.scalar.min,h+8,4);memcpy(&params.scalar.max,h+9,4);
 expected_mr=mr;expected_n=n;expected_k=k;expected_off=off;expected_row=row;expected_a=a;expected_w=w;expected_ca=ca;expected_cb=cb;expected_params=&params;
 if(equivalent_gemm(mr,n,k*4,a,(k+off)*4,w,ca,cb,row*4,32,&params)!=1)return 3;
 free(a);free(w);free(z);free(ca);free(cb);free(sample_a);free(sample_b);
}
if(fgetc(fi)!=EOF||fgetc(fo)!=EOF||calls_a!=count||calls_b!=count)return 6;
printf("%u\n",count);return count==0;
}
'''
L=json.load(open(P/'proof/msg47/tool-pins.json'));assert sha(Path('/usr/bin/gcc'))==L['/usr/bin/gcc']['sha256'];p=D/'product.c';p.write_text(src);cmd=['/usr/bin/gcc','-O2','-ffp-contract=off','-fno-fast-math','-fno-strict-aliasing',str(p),'-o',str(D/'product')];r=subprocess.run(cmd,capture_output=True,text=True,timeout=120);(D/'build.log').write_text(r.stdout+r.stderr);assert not r.returncode,r.stderr;records=[dict(argv=cmd,rc=r.returncode)];cases=json.load(open(N/'gemm.cases.json'));inp=N/'gemm.in';h=sha(inp);assert NS['input_sha256']['gemm']==h;runs=[]
for f in sorted(N.glob('run_gemm_rvv*.stdout')):
 label=f.stem.removeprefix('run_gemm_rvv_');opt=label.split('_')[0];af=N/('run_gemm_neon_'+opt+'_q11.stdout');aa=[json.loads(l)for l in af.read_text().splitlines()];bb=[json.loads(l)for l in f.read_text().splitlines()];assert len(aa)==len(bb)==len(cases);data=bytearray()
 for i,(x,y,c)in enumerate(zip(aa,bb,cases)):
  assert x['index']==y['index']==i and len(x['bits'])==len(y['bits'])==c['mr']*c['n'];assert all(z[k]for z in [x,y]for k in ['inputs','guards','pack','prefix_non_nan']);data.extend(struct.pack('<'+str(2*c['mr']*c['n'])+'I',*(int(u,16)for u in x['bits']+y['bits'])))
 out=D/(label+'.bin');out.write_bytes(data);cmd=[str(D/'product'),str(inp),str(out)];r=subprocess.run(cmd,capture_output=True,text=True,timeout=60);assert not r.returncode,(label,r.stdout,r.stderr);assert int(r.stdout)==len(cases);records.append(dict(argv=cmd,rc=r.returncode,input_sha256=h,worker_output_sha256=sha(out)));runs.append(dict(config=label,cases=len(cases),a_sha256=sha(af),b_sha256=sha(f)))
assert runs and sha(inp)==h;S=dict(rc=0,jobs=a.jobs,formal_complete=False,runs=runs,commands=records,all_profile_runtime_tokens_identical=True,all_call_arguments_and_proxy_counts_checked=True,scope='exact product caller, pointer helper and comparator; checked ABI proxies replay the same inputs and separately validated ISA outputs',caller_body_sha256=hashlib.sha256(pair.encode()).hexdigest(),comparator_body_sha256=hashlib.sha256(comp.encode()).hexdigest());(D/'status.json').write_text(json.dumps(S,indent=2)+'\n');print('product configurations',len(runs),'cases',sum(r['cases']for r in runs))
