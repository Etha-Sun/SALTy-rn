#!/usr/bin/env python3
"""Execute exact public IGEMM helper bodies and the conditional original kernels."""
from pathlib import Path
import json,hashlib,re,subprocess,sys,argparse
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
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32;D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);B=P/'proof/igemm-pair';M=json.loads((B/'manifest.json').read_text());read=lambda n:(B/M['units'][n]['source']).read_text()
 aa=function(read('neon128'),'public_neon_igemm');bb=function(read('rvv128'),'public_rvv_igemm');oo=function(read('neon128'),'observe_pointer');cc=function(read('comparator'),'compare_igemm');runtime_tokens=lambda t:re.sub(r'\s+',' ',re.sub(r'/\*.*?\*/','',t,flags=re.S)).strip()
 for v in [128,256,512]:
  assert runtime_tokens(function(read('neon'+str(v)),'public_neon_igemm'))==runtime_tokens(aa)
  assert runtime_tokens(function(read('rvv'+str(v)),'public_rvv_igemm'))==runtime_tokens(bb)
  for side in ['neon','rvv']:assert runtime_tokens(function(read(side+str(v)),'observe_pointer'))==runtime_tokens(oo)
 bodies={'public_neon_igemm':aa,'public_rvv_igemm':bb,'observe_pointer':oo,'compare_igemm':cc}
 src=(P/'difftest/conditional_kernel.c').read_text().replace('"../impl/','"'+str(P/'impl')+'/');extra='\n'+oo+'\n'+cc+'\n#ifdef SIDE_RVV\n'+bb+'\n#undef ENTRY\n#define ENTRY public_rvv_igemm\n#else\n'+aa+'\n#undef ENTRY\n#define ENTRY public_neon_igemm\n#endif\n';src=src.replace('static int prefix_non_nan;',extra+'\nstatic int prefix_non_nan;');mark='    int guards=1;';assert mark in src;src=src.replace(mark,'''    float *expected=malloc(nc*4); assert(expected);
    for(size_t j=0;j<nc;j++) expected[j]=oracle(0,j,k,e,off,nr,a,z,pad,w,params.scalar.min,params.scalar.max);
    int comparator_ok=compare_igemm(out,expected,nc);
    free(expected); if(comparator_ok!=1) return 7;
'''+mark);(D/'native-helpers.c').write_text(src)
 runner=(P/'difftest/conditional.py').read_text().replace("for kernel in ('gemm', 'igemm'):","for kernel in ('igemm',):");runner=re.sub(r'PKG\s*=\s*Path\(__file__\)\.resolve\(\)\.parents\[1\]','PKG = Path('+repr(str(P))+')',runner);runner=runner.replace("str(PKG / 'difftest/conditional_kernel.c')",repr(str(D/'native-helpers.c'))).replace("        for c in cs:","        cs=[c for c in cs if c['mr']==1 and c['nr']==8 and c['cn']==8]\n        for c in cs:");runner=runner.replace('    start = time.monotonic()',"    state['input_sha256']={k:hashlib.sha256((rd/(k+'.in')).read_bytes()).hexdigest() for k in datasets}\n    start = time.monotonic()").replace("        (rd / 'status.json').write_bytes(data.dump(state))","        assert all(hashlib.sha256((rd/(k+'.in')).read_bytes()).hexdigest()==h for k,h in state['input_sha256'].items())\n        (rd / 'status.json').write_bytes(data.dump(state))");(D/'run_native.py').write_text(runner);cmd=[sys.executable,str(D/'run_native.py'),'--jobs','32','--run-dir',str(D/'native')];r=subprocess.run(cmd,timeout=1500);st=dict(rc=r.returncode,argv=[sys.executable,*sys.argv],commands=[dict(argv=cmd,rc=r.returncode)],formal_complete=False,all_profile_runtime_tokens_identical=True,scope='original IGEMM kernels through exact public wrapper, pointer helper and comparator bodies',body_sha256={n:hashlib.sha256(t.encode()).hexdigest()for n,t in bodies.items()});(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');return r.returncode
if __name__=='__main__':raise SystemExit(main())
