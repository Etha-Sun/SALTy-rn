#!/usr/bin/env python3
"""Cold replay. A failed or incomplete stage cannot certify the package."""
import argparse,hashlib,json,os,resource,shutil,signal,subprocess,sys,time
from pathlib import Path
from environment import repo_root
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.run_dir).resolve();D.mkdir(parents=True,exist_ok=False);records=[];passed=False;error=None

def run(label,cmd,expected=(0,),limit=1800):
 cmd=list(map(str,cmd));start=time.monotonic()
 child=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,start_new_session=True)
 try:out,_=child.communicate(timeout=limit);rc=child.returncode
 except subprocess.TimeoutExpired:
  os.killpg(child.pid,signal.SIGTERM);out,_=child.communicate();rc=124
 (D/(label+'.log')).write_text(out);records.append(dict(label=label,command=cmd,rc=rc,seconds=time.monotonic()-start));print(label,rc,flush=True)
 if rc not in expected:raise RuntimeError(label+': '+out[-1600:])

def py(label,script,*argv,expected=(0,),limit=1800):run(label,[sys.executable,P/'proof'/script,*argv],expected,limit)
def audit(label,log,minimum):py(label,'audit_assumptions.py','--minimum',minimum,'--out',D/(label+'.json'),log)

def qcp(label,unit,ns,flat=True):
 source=unit/'kernel.c';out=unit/'qcp';out.mkdir()
 if flat:
  run(label+'-cpp',['gcc','-E','-CC','-P','-x','c',source,'-o',unit/'flat.c']);source=unit/'flat.c'
 run(label+'-qcp',['timeout','300','prlimit','--as=68719476736','--',R/'.local/qcp/env-exec.sh','qcp','--arch=64','--endian=little','--no-exec-info','--input-file='+str(source),'--coq-output-dir='+str(out),'--coq-logic-path='+ns,'-slp',P/'proof/strategies','RsumStrategies'],limit=330)
 return out/(('flat'if flat else'kernel')+'_goal.v')

try:
 ledger=json.loads((P/'ledger.json').read_text())
 assert (P/'proof/assumptions-allowlist.txt').read_bytes()==(R/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_bytes()
 assert ledger['compilation_flags']==['-O2','-DNDEBUG','-static','-ffp-contract=off']
 assert ledger['vlen']==[128,256,512] and ledger['conditions']==['C-004','C-018']
 import re
 for tree in (P/'spec/coq',P/'proof/checked',P/'proof/strategies',P/'proof/witness'):
  for src in tree.rglob('*.v'):
   code=re.sub(r'\(\*.*?\*\)','',src.read_text(),flags=re.S)
   assert not re.search(r'\b(?:Admitted|admit|Abort|Axiom|Parameter|Conjecture|timeout)\b|addr_of_arrow_field_inv',code),src

 for k,v in ledger['frozen_sources_sha256'].items():assert hashlib.sha256((P/k).read_bytes()).hexdigest()==v,k
 for k,v in ledger['vendored_tool_sha256'].items():assert hashlib.sha256((P/k).read_bytes()).hexdigest()==v,k
 for k,v in ledger['library_identity'].items():assert hashlib.sha256((L/k).read_bytes()).hexdigest()==v,k
 # The complete pin manifest and closure audit are mandatory before rc=0.
 assert ledger.get('release_ready') is True,'development package: release input hashes not sealed'
 for k,v in ledger['package_sha256'].items():assert hashlib.sha256((P/k).read_bytes()).hexdigest()==v,k
 for k,v in ledger['host_tools_sha256'].items():assert hashlib.sha256(Path(shutil.which(k)).resolve().read_bytes()).hexdigest()==v,k
 for k,v in ledger['external_sha256'].items():assert hashlib.sha256((R/k).read_bytes()).hexdigest()==v,k
 py('prepare','prepare.py','--run-dir',D/'prepared',expected=(3,))
 py('original-difftest','run_difftest.py','--jobs',args.jobs,'--run-dir',D/'original-difftest',expected=(3,))
 py('lowered-difftest','run_difftest.py','--jobs',args.jobs,'--run-dir',D/'lowered-difftest','--lowered-neon',D/'prepared/xc/native.c','--lowered-rvv',D/'prepared/rvv/qs8-rsum.Bopt-rvv.lowered.c',expected=(3,))
 py('support','build_support.py','--jobs',args.jobs,'--run-dir',D/'support',expected=(3,))
 py('strategy','build_strategy.py','--jobs',args.jobs,'--run-dir',D/'strategy','--support',D/'support')
 audit('strategy-assumptions',D/'strategy/rsum_strategy_proof.v.log',3)
 py('neon-front','gen_neon_unit.py','--lowered',D/'prepared/xc/neon-original.normalized.c','--out-dir',D/'neon')
 goal=qcp('neon',D/'neon','RsumNeon')
 py('neon-contracts','audit_contracts.py','--isa','neon','--unit',D/'neon/flat.c','--out',D/'neon-contracts.json')
 py('neon-B1','audit_goal.py',goal,'--out',D/'neon-B1.json')
 py('neon-proof','build_neon_checked.py','--jobs',args.jobs,'--support',D/'support','--strategy',D/'strategy','--unit',D/'neon','--run-dir',D/'neon-proof',expected=(3,),limit=3600)
 audit('neon-assumptions',D/'neon-proof/Final.v.log',91)
 for v in (128,256,512):
  unit=D/f'rvv{v}';public=D/f'public{v}';public.mkdir()
  py(f'rvv{v}-front','gen_rvv_unit.py','--vlen',v,'--lowered',D/'prepared/rvv/qs8-rsum.Bopt-rvv.lowered.c','--out-dir',unit)
  goal=qcp(f'rvv{v}',unit,f'RsumRvv{v}')
  py(f'rvv{v}-contracts','audit_contracts.py','--isa','rvv','--vlen',v,'--unit',unit/'flat.c','--out',D/f'rvv{v}-contracts.json')
  py(f'rvv{v}-B1','audit_goal.py',goal,'--out',D/f'rvv{v}-B1.json')
  py(f'rvv{v}-proof','build_rvv_checked.py','--vlen',v,'--jobs',args.jobs,'--support',D/'support','--strategy',D/'strategy','--unit',unit,'--run-dir',D/f'rvv{v}-proof',expected=(3,),limit=3600)
  audit(f'rvv{v}-assumptions',D/f'rvv{v}-proof/Final.v.log',168)
  py(f'public{v}-front','gen_public.py','--vlen',v,'--out',public/'kernel.c');qcp(f'public{v}',public,f'RsumPublic{v}',False)
  py(f'public{v}-proof','build_public.py','--vlen',v,'--support',D/'support','--unit',public/'qcp','--run-dir',D/f'public{v}-proof',expected=(3,))
  audit(f'public{v}-assumptions',D/f'public{v}-proof/Final.v.log',5)
  py(f'witness{v}','build_witness.py','--vlen',v,'--support',D/'support','--unit',public/'qcp','--run-dir',D/f'witness{v}',expected=(3,))
  audit(f'witness{v}-assumptions',D/f'witness{v}/Witness.v.log',1)
  py(f'closure{v}','audit_closure.py','--run-dir',D,'--vlen',v)
 passed=True
except Exception as e:error=str(e);print(error,flush=True)
finally:
 st=dict(command=[sys.executable,*sys.argv],records=records,jobs=args.jobs,passed=passed,partial=not passed,whole_kernel_verified=passed,error=error,rc=0 if passed else 1,maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
 (D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
sys.exit(st['rc'])
