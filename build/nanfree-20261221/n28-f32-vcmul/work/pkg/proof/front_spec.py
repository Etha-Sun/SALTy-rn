#!/usr/bin/env python3
"""Regenerate caller/comparator VCs against verbatim kernel contracts."""
import argparse,json,os,resource,shutil,subprocess,time
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--repo',type=Path,required=True);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--suffix',default='');a=p.parse_args()
PKG=Path(__file__).resolve().parents[1];root=a.repo.resolve();rd=a.run_dir.resolve();env=root/'.local/qcp/env-exec.sh'
flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];base=[]
for d,n in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C28'),('strat','C28Strategies')]:base+=['-Q',str(rd/d),n]
status=dict(partial=True,whole_kernel_verified=False,commands=[],rc=1)
def run(label,argv,memory=34359738368):
 cmd=['timeout','900','prlimit',f'--as={memory}','--',*map(str,argv)];t=time.monotonic()
 z=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,env=dict(os.environ,PYTHONDONTWRITEBYTECODE='1'))
 (rd/(label+a.suffix+'.log')).write_text(z.stdout+z.stderr);status['commands'].append(dict(label=label,argv=cmd,rc=z.returncode,seconds=time.monotonic()-t,children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss))
 if z.returncode:raise RuntimeError(label+': rc='+str(z.returncode))
 print(label,'passed',flush=True)
try:
 stem='c28_compare_array'
 run('generate-'+stem,[env,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(PKG/f'proof/strategies/{stem}.strategies'),'--coq-output-dir='+str(rd/'strat'),'--coq-logic-path=C28Strategies'],memory=68719476736)
 shutil.copyfile(PKG/f'proof/strategies/{stem}_strategy_proof.v',rd/f'strat/{stem}_strategy_proof.v')
 for part in ['goal','proof']:run(stem+'-'+part,[env,*flags,*base,rd/f'strat/{stem}_strategy_{part}.v'])
 for v in [128,256,512]:
  unit=rd/(f'spec{v}'+a.suffix)
  run(f'generate-spec{v}',['python3',PKG/'proof/gen_spec.py','--vlen',v,'--neon',rd/'neon128/kernel.c','--rvv',rd/f'rvv{v}/kernel.c','--out',unit])
  run(f'spec{v}-cpp',['gcc','-E','-P','-CC','-nostdinc',unit/'kernel.c','-o',unit/'flat.c'])
  run(f'spec{v}-qcp',[env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(unit/'flat.c'),'--coq-output-dir='+str(unit/'qcp'),'--coq-logic-path=C28spec'+str(v),'-slp',PKG/'proof/strategies','C28Strategies'],memory=68719476736)
  run(f'spec{v}-b1',['python3',PKG/'tools/scan_goal.py',unit/'qcp/flat_goal.v'])
  assert '0 VCs with duplicate-address LHS' in (rd/(f'spec{v}-b1'+a.suffix+'.log')).read_text()
  run(f'spec{v}-goal',[env,*flags,*base,'-Q',unit/'qcp','C28spec'+str(v),unit/'qcp/flat_goal.v'])
 status['rc']=3
except Exception as e:status['error']=repr(e)
finally:(rd/('spec-front-status'+a.suffix+'.json')).write_text(json.dumps(status,indent=2)+'\n')
raise SystemExit(status['rc'])
