#!/usr/bin/env python3
"""Replay frozen GEMM counterexamples and original native helper bodies."""
from pathlib import Path
import argparse,hashlib,json,re,subprocess,sys,time
P=Path(__file__).resolve().parents[2];ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--mode',choices=['original','conditional','helpers'],required=True);a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();extra={}
if a.mode=='original':
 s=(P/'difftest/original_replay.py').read_text();s=s.replace("for kernel,ind in [('gemm',False),('igemm',True)]:","for kernel,ind in [('gemm',False)]:");s=s.replace('WORK=pathlib.Path(__file__).resolve().parents[1]','WORK=pathlib.Path('+repr(str(P))+')');s=s.replace("if args.jobs!=32: ap.error('new batches must configure --jobs 32')","assert args.jobs in [8,32]").replace("'jobs':32","'jobs':args.jobs");old="else: assert dest.read_bytes()==actual,'cex/expected.json differs byte-for-byte'";assert old in s;s=s.replace(old,"else:\n        frozen=json.loads(dest.read_text());frozen['cases']={k:v for k,v in frozen['cases'].items()if k=='gemm'};frozen['results']={k:v for k,v in frozen['results'].items()if k.startswith('gemm_')};assert dump(frozen)==actual,'frozen GEMM counterexample projection changed'")
else:
 s=(P/'difftest/conditional.py').read_text();s=s.replace('PKG = Path(__file__).resolve().parents[1]','PKG = Path('+repr(str(P))+')').replace('assert args.jobs == 32','assert args.jobs in [8,32]').replace('jobs=32','jobs=args.jobs').replace('max_workers=32','max_workers=args.jobs').replace("for kernel in ('gemm', 'igemm'):","for kernel in ('gemm',):");s=s.replace('        for c in cs:',"        cs=[c for c in cs if c['nr']==8 and c['cn']==8]\n        for c in cs:")
 if a.mode=='helpers':
  def function(t,n):
   m=re.search(r'\b(?:void|int) '+n+r'\s*\(',t);assert m;n0=m.start();k=t.index('{',t.index('*/',t.index('/*@ With',n0))+2);depth=0
   for end in range(k,len(t)):
    if t[end]=='{':depth+=1
    elif t[end]=='}':
     depth-=1
     if not depth:return t[n0:end+1]
   raise AssertionError(n)
  U=json.load(open(P/'proof/msg47/public/units.json'));read=lambda n:(P/'proof/msg47/public'/U[n]['source']).read_text();aa=function(read('neon128'),'public_neon_gemm');bb=function(read('rvv128'),'public_rvv_gemm');oo=function(read('neon128'),'observe_pointer');cc=function((P/'proof/gemm-public-components-msg42/comparator/comparator.c').read_text(),'compare_igemm');tokens=lambda t:re.sub(r'\s+',' ',re.sub(r'/\*.*?\*/','',t,flags=re.S)).strip()
  for v in [128,256,512]:
   assert tokens(function(read('neon'+str(v)),'public_neon_gemm'))==tokens(aa)
   assert tokens(function(read('rvv'+str(v)),'public_rvv_gemm'))==tokens(bb)
  bodies={'public_neon_gemm':aa,'public_rvv_gemm':bb,'observe_pointer':oo,'compare_igemm':cc};src=(P/'difftest/conditional_kernel.c').read_text().replace('"../impl/','"'+str(P/'impl')+'/');insert='\n'+oo+'\n'+cc+'\n#ifdef SIDE_RVV\n'+bb+'\n#undef ENTRY\n#define ENTRY public_rvv_gemm\n#else\n'+aa+'\n#undef ENTRY\n#define ENTRY public_neon_gemm\n#endif\n';src=src.replace('static int prefix_non_nan;',insert+'\nstatic int prefix_non_nan;');mark='    int guards=1;';assert mark in src;src=src.replace(mark,'''    float *expected=malloc(nc*4); assert(expected);
    for(size_t m=0;m<mr;m++) {
      for(size_t j=0;j<nc;j++) expected[j]=oracle(m,j,k,e,off,nr,a,z,pad,w,params.scalar.min,params.scalar.max);
      if(compare_igemm(out+m*row,expected,nc)!=1) return 7;
    }
    free(expected);
'''+mark);(D/'native-helpers.c').write_text(src);s=s.replace("str(PKG / 'difftest/conditional_kernel.c')",repr(str(D/'native-helpers.c')));extra=dict(helper_body_sha256={n:hashlib.sha256(t.encode()).hexdigest()for n,t in bodies.items()},all_profile_runtime_tokens_identical=True)
 s=s.replace('    start = time.monotonic()',"    state['input_sha256']={k:hashlib.sha256((rd/(k+'.in')).read_bytes()).hexdigest() for k in datasets}\n    start = time.monotonic()").replace("        (rd / 'status.json').write_bytes(data.dump(state))","        assert all(hashlib.sha256((rd/(k+'.in')).read_bytes()).hexdigest()==h for k,h in state['input_sha256'].items())\n        (rd / 'status.json').write_bytes(data.dump(state))")
p=D/'runner.py';p.write_text(s);cmd=[sys.executable,str(p),'--jobs',str(a.jobs),'--run-dir',str(D/'native')];r=subprocess.run(cmd,timeout=1800);S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,mode=a.mode,rc=r.returncode,formal_complete=False,commands=[dict(argv=cmd,rc=r.returncode)],seconds=time.monotonic()-start,**extra);(D/'status.json').write_text(json.dumps(S,indent=2)+'\n');sys.exit(r.returncode)
