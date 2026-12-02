#!/usr/bin/env python3
"""Execute the exact product caller on identical worker inputs through checked ABI output proxies."""
from pathlib import Path
import argparse,json,re,hashlib,subprocess,time,sys,struct
P=Path(__file__).resolve().parents[1]
def function(s,name):
 m=re.search(r'(?:void|int) '+name+r'\s*\(',s);assert m;start=m.start();i=s.index('/*@ With',start);j=s.index('*/',i)+2;k=s.index('{',j);depth=0
 for end in range(k,len(s)):
  if s[end]=='{':depth+=1
  elif s[end]=='}':
   depth-=1
   if depth==0:return s[start:end+1]
 raise AssertionError(name)
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--native-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);args=ap.parse_args();assert args.jobs==32;D=args.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);N=args.native_dir.resolve();NS=json.loads((N/'status.json').read_text());assert NS['rc']==0 and NS['passed'];B=P/'proof/igemm-pair';M=json.loads((B/'manifest.json').read_text());pair=function((B/M['units']['pair128']['source']).read_text(),'equivalent_igemm');comp=function((B/M['units']['comparator']['source']).read_text(),'compare_igemm');runtime_tokens=lambda t:re.sub(r'\s+',' ',re.sub(r'/\*.*?\*/','',t,flags=re.S)).strip()
 for v in [256,512]:assert runtime_tokens(function((B/M['units']['pair'+str(v)]['source']).read_text(),'equivalent_igemm'))==runtime_tokens(pair)
 sig=pair[:pair.index('/*@ With')];proxy=sig.replace('int equivalent_igemm','void public_neon_igemm').replace('float* restrict c_neon,\n float* restrict c_rvv,','float* restrict c,');assert not re.search(r'\bc_(?:neon|rvv)\b',proxy)
 prelude='''#include <stdint.h>
#include <stddef.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
struct xnn_f32_minmax_params { struct { float min,max; } scalar; };
static float *sample_a,*sample_b,*expected_ca,*expected_cb,*expected_w,*expected_z;
static const float **expected_table;
static struct xnn_f32_minmax_params *expected_params;
static size_t expected_n,expected_k,expected_e,expected_off,expected_row;
static unsigned calls_a,calls_b;
'''
 check='''if(mr!=1||nc!=expected_n||kc!=expected_k*4||ks!=expected_e*sizeof(void*)||
 a!=expected_table||w!=expected_w||c!=DEST||cm_stride!=expected_row*4||cn_stride!=32||
 a_offset!=expected_off*4||zero!=expected_z||params!=expected_params)exit(4);
 memcpy(c,SAMPLE,4*nc);CALLS++;
'''
 source=prelude+proxy+'{'+check.replace('DEST','expected_ca').replace('SAMPLE','sample_a').replace('CALLS','calls_a')+'}\n'+proxy.replace('public_neon_igemm','public_rvv_igemm')+'{'+check.replace('DEST','expected_cb').replace('SAMPLE','sample_b').replace('CALLS','calls_b')+'}\n'+comp+'\n'+pair+r'''
static void read_exact(FILE *f,void *p,size_t n){if(fread(p,1,n,f)!=n)exit(2);}
int main(int argc,char **argv){if(argc!=3||sizeof(void*)!=8)return 2;
 FILE *fi=fopen(argv[1],"rb"),*fo=fopen(argv[2],"rb");if(!fi||!fo)return 2;
 uint32_t count;read_exact(fi,&count,4);
 for(uint32_t idx=0;idx<count;idx++){
  uint32_t h[10];read_exact(fi,h,sizeof(h));
  size_t n=h[1],k=h[2],e=h[3],off=h[4],an=e*(k+off),zn=k+off;
  if(h[0]!=1||!n||!k||!e||h[5]!=8||h[6]!=8)return 2;
  size_t wn=((n+7)/8)*8*(1+e*k),row=((n+7)/8)*8+h[7];
  float *a=malloc(an*4),*w=malloc(wn*4),*z=malloc(zn*4);
  uint32_t *pad=malloc(e*4);const float **table=malloc(e*sizeof(float*));
  float *ca=malloc(row*4),*cb=malloc(row*4);sample_a=malloc(n*4);sample_b=malloc(n*4);
  if(!a||!w||!z||!pad||!table||!ca||!cb||!sample_a||!sample_b)return 2;
  read_exact(fi,a,an*4);read_exact(fi,z,zn*4);read_exact(fi,w,wn*4);read_exact(fi,pad,e*4);
  for(size_t j=0;j<zn;j++){uint32_t u;memcpy(&u,z+j,4);if(u!=0)return 2;}
  for(size_t j=0;j<e;j++)table[j]=pad[j]?z:a+j*(k+off);
  read_exact(fo,sample_a,n*4);read_exact(fo,sample_b,n*4);
  struct xnn_f32_minmax_params params;memcpy(&params.scalar.min,h+8,4);memcpy(&params.scalar.max,h+9,4);
  expected_n=n;expected_k=k;expected_e=e;expected_off=off;expected_row=row;
  expected_ca=ca;expected_cb=cb;expected_w=w;expected_z=z;expected_table=table;expected_params=&params;
  if(equivalent_igemm(1,n,k*4,e*sizeof(void*),table,w,ca,cb,row*4,32,off*4,z,&params)!=1)return 3;
  free(a);free(w);free(z);free(pad);free(table);free(ca);free(cb);free(sample_a);free(sample_b);
 }
 if(fgetc(fi)!=EOF||fgetc(fo)!=EOF||calls_a!=count||calls_b!=count)return 6;
 printf("%u\n",count);return count==0;
}
'''
 ledger=json.loads((P/'ledger.json').read_text());assert hashlib.sha256(Path('/usr/bin/gcc').read_bytes()).hexdigest()==ledger['external_tools']['/usr/bin/gcc']
 src=D/'pair-runtime.c';src.write_text(source);cmd=['/usr/bin/gcc','-O2','-ffp-contract=off','-fno-fast-math','-fno-strict-aliasing',str(src),'-o',str(D/'pair-runtime')];start=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=120);(D/'build.log').write_text(r.stdout+r.stderr);assert r.returncode==0,r.stderr;records=[dict(argv=cmd,rc=r.returncode)];runs=[];cases=json.loads((N/'igemm.cases.json').read_text());inp=N/'igemm.in';input_hash=hashlib.sha256(inp.read_bytes()).hexdigest();assert NS['input_sha256']['igemm']==input_hash
 for f in sorted(N.glob('run_igemm_rvv*.stdout')):
  label=f.stem.removeprefix('run_igemm_rvv_');opt=label.split('_')[0];af=N/('run_igemm_neon_'+opt+'_q7.stdout');aa=[json.loads(x)for x in af.read_text().splitlines()];bb=[json.loads(x)for x in f.read_text().splitlines()];assert len(aa)==len(bb)==len(cases);out=D/(label+'.outputs.bin');payload=bytearray()
  for i,(a,b,c)in enumerate(zip(aa,bb,cases)):
   assert a['index']==b['index']==i and len(a['bits'])==len(b['bits'])==c['n']
   assert all(x[key]for x in [a,b]for key in ['guards','inputs','pack','prefix_non_nan'])
   payload.extend(struct.pack('<'+str(2*c['n'])+'I',*(int(u,16)for u in a['bits']+b['bits'])))
  out.write_bytes(payload);run=[str(D/'pair-runtime'),str(inp),str(out)];r=subprocess.run(run,capture_output=True,text=True,timeout=60);assert r.returncode==0,(label,r.stdout,r.stderr);assert int(r.stdout)==len(cases);records.append(dict(argv=run,rc=r.returncode,original_worker_input_sha256=input_hash,worker_outputs_sha256=hashlib.sha256(payload).hexdigest()));runs.append(dict(config=label,cases=len(cases),a_output_sha256=hashlib.sha256(af.read_bytes()).hexdigest(),b_output_sha256=hashlib.sha256(f.read_bytes()).hexdigest()))
 st=dict(rc=0,formal_complete=False,jobs=32,scope='exact host product caller/comparator on the same serialized inputs as the separately checked ISA workers; proxies verify every call argument and replay worker outputs',commands=records,runs=runs,seconds=time.monotonic()-start,original_worker_input_sha256=input_hash,caller_body_sha256=hashlib.sha256(pair.encode()).hexdigest(),comparator_body_sha256=hashlib.sha256(comp.encode()).hexdigest(),all_profile_runtime_tokens_identical=True,all_call_arguments_and_proxy_counts_checked=True);(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print(len(runs),sum(x['cases']for x in runs));return 0
if __name__=='__main__':raise SystemExit(main())
