#!/usr/bin/env python3
"""Fresh E1 replay. Only a complete jobs=32 run may return zero."""
import sys
sys.dont_write_bytecode=True
from paths import PKG,LIB,QCP,TOOLS
from runtime import Runner
from prove_unit import prove,audit_text
from pathlib import Path
import argparse,json,hashlib,re,shutil,sys,shlex,traceback

def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def prepare(r):
 rd=r.rd
 for d in ['rvv','neon','own','strategies']:(rd/'coq'/d).mkdir(parents=True,exist_ok=True)
 for part,names in [('rvv',['RvvModel','RvvNan','DiffLib']),('neon',['NeonLib','NeonLibFacts','NeonLibLengths'])]:
  for n in names:shutil.copyfile(LIB/part/(n+'.v'),rd/'coq'/part/(n+'.v'))
 for f in (PKG/'proof/coq').glob('*.v'):shutil.copyfile(f,rd/'coq/own'/f.name)
 layers=[ [('rvv','RvvModel'),('neon','NeonLib')],
 [('rvv','RvvNan'),('rvv','DiffLib'),('neon','NeonLibFacts'),('neon','NeonLibLengths')],
 [('own',n) for n in ['Model','AddressFacts','MemSplit','NeonLane','SpecMemory']],
 [('own','RvvLists'),('own','NeonLists')],
 [('own',n) for n in ['RvvMemory','NeonMemory','Numeric','FloatBridge']],
 [('own','LaneBridge')],[('own','Observation')]]
 if (rd/'coq/own/Witness.v').exists():layers.append([('own','Witness')])
 for layer in layers:r.pool(lambda x:r.coq('model-'+x[1],rd/'coq'/x[0]/(x[1]+'.v')),layer)
 # Strategies are snapshotted once, so development edits cannot race a run.
 strat=rd/'strategy-src';shutil.copytree(PKG/'proof/strategies',strat,ignore=shutil.ignore_patterns('__pycache__'))
 for name in ['c34_array','c34_compare_array']:
  r.run(name+'-gen',[QCP/'env-exec.sh','StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(strat/(name+'.strategies')),'--coq-output-dir='+str(rd/'coq/strategies'),'--coq-logic-path=C34Strategies'])
  shutil.copyfile(strat/(name+'_strategy_proof.v'),rd/'coq/strategies'/(name+'_strategy_proof.v'))
  for suffix in ['_strategy_goal','_strategy_proof']:r.coq(name+suffix,rd/'coq/strategies'/(name+suffix+'.v'))
 r.run('lower',[sys.executable,PKG/'proof/lower.py',rd/'lower'],seconds=900)
 units=[]
 nu=rd/'neon'
 r.run('neon-gen',[sys.executable,PKG/'proof/gen_neon_unit.py',rd/'lower/neon/neon.normalized.c',nu])
 units.append((nu,'C34Neon',['-Q',nu/'layout','C34NeonLayout']))
 for v in [128,256,512]:
  u=rd/f'rvv{v}'
  r.run('rvv-gen'+str(v),[sys.executable,PKG/'proof/gen_rvv_unit.py',v,rd/'lower/rvv/qu8-f32-vcvt.Bopt-rvv.lowered.c',u])
  units.append((u,'C34Rvv'+str(v),['-Q',u/'layout','C34Layout'+str(v)]))
  sp=rd/f'spec{v}';r.run('spec-gen'+str(v),[sys.executable,PKG/'proof/gen_spec_unit.py',v,nu/'kernel.c',u/'kernel.c',sp])
  units.append((sp,'C34Spec'+str(v),[]))
 def unit(item):
  u,ns,extra=item
  if (u/'layout/Layout.v').exists():r.coq(ns+'-layout',u/'layout/Layout.v',extra)
  (u/'flat').mkdir()
  r.run(ns+'-cpp',['gcc','-E','-P','-CC','-nostdinc',u/'kernel.c','-o',u/'flat/kernel.c'])
  r.run(ns+'-qcp',[QCP/'env-exec.sh','qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(u/'flat/kernel.c'),'--coq-output-dir='+str(u/'qcp'),'--coq-logic-path='+ns,'-slp',strat,'C34Strategies'],mem=64)
  extra=[*extra,'-Q',u/'qcp',ns];r.coq(ns+'-goal',u/'qcp/kernel_goal.v',extra)
  (u/'meta.json').write_text(json.dumps(dict(ns=ns,extra=list(map(str,extra))),indent=2)+'\n')
  return str(u.relative_to(rd))
 r.state['units']=r.pool(unit,units);r.state['gates']['fresh_models_lowering_qcp']=True;r.save()

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--stage',choices=['prepare','proofs']);a=ap.parse_args()
 assert a.jobs in (8,32)
 if not a.stage:assert a.jobs==32,'final gate requires --jobs 32'
 rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir()),'empty run directory required';rd.mkdir(parents=True,exist_ok=True)
 r=Runner(rd,a.jobs);r.state.update(argv=[sys.executable,*sys.argv],command_line=shlex.join([sys.executable,*sys.argv]),stage=a.stage)
 try:
  ledger=json.loads((PKG/'ledger.json').read_text())
  expected={'impl/qu8-f32-vcvt.Bopt-rvv.c': '448b67ec6e14d4b4d6ac76a06b311affcd434e1c7578bf9448125609d203ff0f', 'impl/qu8-f32-vcvt.harness.c': 'd98c062585127c64d20ee209ddffec2e7032463b2f4944e62e963df55ac9f0af', 'impl/qu8-f32-vcvt.A-neon.c': 'eaeb29597359201f0e2e13a964c0e883f08af9120ae4ee95360a96cadfbe8fd1'}
  assert ledger['frozen_sources_sha256']==expected
  r.state.update(ledger_sha256=sha(PKG/'ledger.json'),frozen_sources_sha256=expected,library=ledger['library'])
  for rel,digest in ledger['frozen_sources_sha256'].items():assert sha(PKG/rel)==digest,rel
  for rel,digest in ledger['tools_vendor_sha256'].items():assert sha(PKG/'tools-vendor'/rel)==digest,rel
  assert sha(LIB/'MANIFEST-v175.json')==ledger['library']['manifest_sha256']
  assert sha(LIB/'SHA256SUMS-v175')==ledger['library']['sha256sums_sha256']
  for rel,digest in json.loads((LIB/'MANIFEST-v175.json').read_text())['sources'].items():assert sha(LIB/rel)==digest,rel
  for rel,digest in ledger.get('package_sha256',{}).items():
   assert not Path(rel).name.endswith('.cache'),rel
   assert sha(PKG/rel)==digest,rel
  from toolchain import external_tools
  for name,path in external_tools().items(): assert sha(path)==ledger['external_tools_sha256'][name],name
  r.state['gates']['identity']=True;prepare(r)
  if a.stage=='prepare':r.state['rc']=3;return 3
  allow={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  r.state['proof_units']={}
  # The shared comparator/specification is checked before the long body replay.
  for rel in sorted(r.state['units'],key=lambda x:(not x.startswith('spec'),x)):
   u=rd/rel;m=json.loads((u/'meta.json').read_text());st=prove(r,u,m['ns'],m['extra'],allow)
   r.state['proof_units'][rel]=st;r.save()
  if a.stage:r.state['rc']=3;return 3
  # Final artifact gates are deliberately mandatory; historical records never pass these.
  from gates import finish
  finish(r,ledger,allow)
  for rel,digest in ledger['package_sha256'].items():assert sha(PKG/rel)==digest,rel
  r.state['gates']['package_identity_after_replay']=True
  r.state.update(passed=True,partial=False,whole_kernel_verified=True,rc=0);return 0
 except Exception as e:
  traceback.print_exc();r.state.update(error=str(e),rc=1);return 1
 finally:r.save()
if __name__=='__main__':sys.exit(main())
