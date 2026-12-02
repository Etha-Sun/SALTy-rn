"""Reproduce both pinned lowerings in an independent run directory."""
import argparse,hashlib,json,os,resource,subprocess,sys,time
from pathlib import Path
from paths import PKG,REPO,LIB
p=argparse.ArgumentParser();p.add_argument('--run-dir',required=True);a=p.parse_args();r=Path(a.run_dir).resolve();r.mkdir(parents=True,exist_ok=False)
cmds=[];s=dict(rc=3,partial=True,whole_kernel_verified=False,commands=cmds)
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def run(label,args):
 cmd=['timeout','300','prlimit','--as=68719476736','--',*map(str,args)];t=time.monotonic()
 with (r/(label+'.log')).open('w') as f:p=subprocess.run(cmd,cwd=PKG,stdout=f,stderr=subprocess.STDOUT,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(REPO)))
 cmds.append(dict(argv=cmd,rc=p.returncode,seconds=time.monotonic()-t,timeout=300,memory_bytes=64*1024**3))
 if p.returncode:raise RuntimeError(label+': rc='+str(p.returncode))
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 for name,h in ledger['sources'].items():assert sha(PKG/name)==h,name
 for name,h in ledger['tools_vendor'].items():assert sha(PKG/name)==h,name
 for name,h in ledger['library']['manifests'].items():assert sha(LIB/name)==h,name
 tool=PKG/'tools-vendor/rvv_ptr_lower.py'
 run('native-neon',[sys.executable,tool,PKG/'impl/qu8-rsum.A-neon.c','--isa','neon','--entry','test_neon','--out-dir',r/'native-neon'])
 run('neon-cpp',['gcc','-E','-P','-CC','-nostdinc','-I',LIB/'neon','-include',PKG/'proof/neon-preamble.h',r/'native-neon/qu8-rsum.A-neon.normalized.c','-o',r/'neon.i'])
 run('lower-neon',[sys.executable,tool,r/'neon.i','--isa','neon','--preprocessed','--entry','test_neon','--config',PKG/'tools-vendor/config-neon-xc.json','--out-dir',r/'neon'])
 run('lower-rvv',[sys.executable,tool,PKG/'impl/qu8-rsum.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--do-while-normalise','--out-dir',r/'rvv'])
 s.update(rc=0,partial=False,lowering_passed=True,artifacts_sha256={str(p.relative_to(r)):sha(p) for d in ['native-neon','neon','rvv'] for p in sorted((r/d).glob('*')) if p.is_file()})
except Exception as e:s.update(rc=1,error=str(e))
finally:s['resource_children']=list(resource.getrusage(resource.RUSAGE_CHILDREN));(r/'status.json').write_text(json.dumps(s,indent=2)+'\n')
print(json.dumps({k:v for k,v in s.items() if k in ['rc','error','lowering_passed']}));sys.exit(s['rc'])
