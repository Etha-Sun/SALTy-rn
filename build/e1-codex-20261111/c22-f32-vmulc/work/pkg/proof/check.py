#!/usr/bin/env python3
"""Fresh E1 replay. Exit zero only after every body, profile, and evidence gate passes."""
import argparse,hashlib,json,os,re,resource,shutil,subprocess,sys,time
from datetime import datetime,timezone
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--repo',type=Path);p.add_argument('--until',choices=['prepare','all'],default='all');a=p.parse_args()
assert a.jobs in (8,32)
assert a.until!='all' or a.jobs==32,'Complete gates require --jobs 32.'
root=a.repo or os.environ.get('VEKTO_REPO')
if not root:
 root=next((d for d in [*PKG.parents,*Path.cwd().parents,Path.cwd()] if (d/'.local/qcp/env-exec.sh').exists()),None)
assert root,'Set VEKTO_REPO or pass --repo.'
ROOT=Path(root).resolve();LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.3';ENV=ROOT/'.local/qcp/env-exec.sh';TOOL=PKG/'tools-vendor/rvv_ptr_lower'
rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir()),'Run directory must be empty.';rd.mkdir(parents=True,exist_ok=True)
started=time.monotonic();status=dict(argv=[sys.executable,*sys.argv],cwd=str(Path.cwd()),started_utc=datetime.now(timezone.utc).isoformat(),jobs=a.jobs,partial=True,whole_kernel_verified=False,passed=False,rc=1,commands=[],gates={})
env=dict(os.environ,VEKTO_REPO=str(ROOT),RVV_PTR_LOWER_REPO=str(ROOT),VEKTO_JOBS=str(a.jobs),PYTHONDONTWRITEBYTECODE='1')
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
allowed={x.split('#')[0].strip() for x in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if x.split('#')[0].strip()}
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def save():
 status['seconds']=time.monotonic()-started;(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
def run(label,cmd,seconds=900,memory=34359738368):
 argv=['timeout',str(seconds),'prlimit',f'--as={memory}','--',*map(str,cmd)];t=time.monotonic();usage=resource.getrusage(resource.RUSAGE_CHILDREN)
 z=subprocess.run(argv,cwd=rd,capture_output=True,text=True,env=env)
 after=resource.getrusage(resource.RUSAGE_CHILDREN);(rd/(label+'.log')).write_text(z.stdout+z.stderr)
 status['commands'].append(dict(label=label,argv=argv,cwd=str(rd),rc=z.returncode,seconds=time.monotonic()-t,timeout_seconds=seconds,memory_bytes=memory,children_maxrss_kib=after.ru_maxrss,children_user_seconds=after.ru_utime-usage.ru_utime,children_system_seconds=after.ru_stime-usage.ru_stime));save()
 if z.returncode:raise RuntimeError(f'{label}: rc={z.returncode}; see {label}.log')
 print(label,'passed',flush=True);return z.stdout+z.stderr
base=[]
for physical,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C22'),('strat','C22Strategies'),('nstrat','C22NeonStrategies')]:
 d=rd/physical;d.mkdir();base+=['-Q',d,logical]
def coqc(label,path,extra=()):return run(label,[ENV,*flags,*base,*extra,path])
def audit(text):
 used=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',text,re.M))-{'Axioms'};assert not used-allowed,sorted(used-allowed)
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 assert (PKG/'spec/observation.v').read_bytes()==(PKG/'proof/coq/Observation.v').read_bytes()
 for rel,digest in ledger['package_sha256'].items():assert sha(PKG/rel)==digest,rel
 for rel,digest in ledger['dependency_sha256'].items():assert sha(ROOT/rel)==digest,rel
 for name,digest in ledger['system_tools_sha256'].items():assert sha(Path(shutil.which(name)))==digest,name
 for path in list((PKG/'proof/coq').glob('*.v'))+list((PKG/'proof/manual').glob('*.inc'))+list((PKG/'proof/strategies').glob('*.v')):
  assert not re.search(r'(?m)^\s*(?:Axiom|Parameter|Admitted)\b|\badmit\b|\baddr_of_arrow_field_inv\b|\btimeout\s+\d',path.read_text()),path
 for rel,digest in ledger['library_sha256'].items():assert sha(LIB/rel)==digest,rel
 for line in (LIB/'SHA256SUMS').read_text().splitlines():
  digest,rel=line.split(None,1);assert sha(LIB/rel.strip())==digest,rel
 for rel,digest in ledger['frozen_sources_sha256'].items():assert sha(PKG/rel)==digest,rel
 assert ledger['compile_flags']==['-O2','-fno-fast-math','-ffp-contract=off']
 status['gates']['identity']=True
 # Fresh dependency compilation; no historical .vo is copied.
 for name in ['RvvModel','RvvNan']:
  shutil.copyfile(LIB/f'rvv/{name}.v',rd/f'rvv/{name}.v');coqc('lib-'+name,rd/f'rvv/{name}.v')
 for name in ['NeonLib','NeonLibFacts']:
  shutil.copyfile(LIB/f'neon/{name}.v',rd/f'neon/{name}.v');coqc('lib-'+name,rd/f'neon/{name}.v')
 for name in ['Model','Address','Numeric','Memory','NeonLane','Observation','Witness']:
  shutil.copyfile(PKG/f'proof/coq/{name}.v',rd/f'own/{name}.v');txt=coqc('coq-'+name,rd/f'own/{name}.v')
 # Assumptions are printed in a Require-only module so names remain fully qualified.
 (rd/'own/Audit.v').write_text('Require C22.Address C22.Witness C22.Numeric C22.NeonLane C22.Observation.\nPrint Assumptions C22.Address.local_field_address.\nPrint Assumptions C22.Witness.spec_witness.\nPrint Assumptions C22.Numeric.neon_mul_qcp.\nPrint Assumptions C22.NeonLane.append_neon.\nPrint Assumptions C22.Observation.related_outputs.\n')
 audit(coqc('numeric-assumptions',rd/'own/Audit.v'))
 for name in ['c14_array','scalar']:
  run(name+'-generate',[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(PKG/f'proof/strategies/{name}.strategies'),'--coq-output-dir='+str(rd/'strat'),'--coq-logic-path=C22Strategies'])
  shutil.copyfile(PKG/f'proof/strategies/{name}_strategy_proof.v',rd/f'strat/{name}_strategy_proof.v')
  for part in ['goal','proof']:coqc(name+'-'+part,rd/f'strat/{name}_strategy_{part}.v')
 run('neon-strategy-generate',[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(LIB/'neon/strategies/neon_array.strategies'),'--coq-output-dir='+str(rd/'nstrat'),'--coq-logic-path=C22NeonStrategies'])
 (rd/'nstrat/neon_array_strategy_proof.v').write_text((LIB/'neon/strategies/neon_array_strategy_proof.v').read_text().replace('From neon_array Require Import','From C22NeonStrategies Require Import'))
 for part in ['goal','proof']:coqc('neon-strategy-'+part,rd/f'nstrat/neon_array_strategy_{part}.v')
 status['gates']['fresh_models_strategies_witness']=True
 # Parser declarations only; every intrinsic contract is included verbatim later.
 nr=rd/'lower-neon';nr.mkdir();rr=rd/'lower-rvv'
 prelude='''#include "@LIB@/neon/neon_types.h"
#define NULL ((void *)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_f32_default_params { char nothing; };
void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;
float32x4_t vld1q_dup_f32(const float*);
float32x4_t vld1q_f32(const float*);
float32x4_t vmulq_f32(float32x4_t,float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1q_f32(float*,float32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
#include "@SOURCE@"
'''.replace('@LIB@',str(LIB)).replace('@SOURCE@',str(PKG/'impl/f32-vmulc.A-neon.c'))
 (nr/'parser.c').write_text(prelude)
 run('neon-parser-cpp',['gcc','-E','-P','-CC','-nostdinc',nr/'parser.c','-o',nr/'neon.i'])
 run('lower-neon',['python3',TOOL/'rvv_ptr_lower.py',nr/'neon.i','--isa','neon','--preprocessed','--config',TOOL/'config-neon-xc.json','--entry','test_neon','--out-dir',nr])
 run('lower-rvv',['python3',TOOL/'rvv_ptr_lower.py',PKG/'impl/f32-vmulc.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rr])
 for path in [nr/'neon.lowering.json',rr/'f32-vmulc.Bopt-rvv.lowering.json']:
  data=json.loads(path.read_text());assert not data.get('rejections');assert not data.get('copy_types')
 status['gates']['approved_lowering']=True
 def frontend(tag,layout=None):
  u=rd/('unit-'+tag);extra=[]
  if layout:
   extra=['-Q',u/'layout',layout];coqc(tag+'-layout',u/'layout/Layout.v',extra)
  run(tag+'-cpp',['gcc','-E','-P','-CC','-nostdinc',u/'kernel.c','-o',u/'flat.c'])
  cmd=[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(u/'flat.c'),'--coq-output-dir='+str(u/'qcp'),'--coq-logic-path=C22'+tag,'-slp',PKG/'proof/strategies','C22Strategies']
  if tag=='neon':cmd+=['-slp',LIB/'neon/strategies','C22NeonStrategies']
  run(tag+'-qcp',cmd,memory=68719476736)
  txt=run(tag+'-b1',['python3',PKG/'tools/scan_goal.py',u/'qcp/flat_goal.v']);assert '0 VCs with duplicate-address LHS' in txt and re.search(r'[1-9][0-9]* VCs',txt)
  coqc(tag+'-goal',u/'qcp/flat_goal.v',[*extra,'-Q',u/'qcp','C22'+tag])
 run('unit-neon',['python3',PKG/'proof/gen_units.py','--lib',LIB,'--isa','neon','--lowered',nr/'neon.normalized.c','--out',rd/'unit-neon'])
 frontend('neon','C22Layoutneon128')
 for v in [128,256,512]:
  suffix='' if v==128 else str(v);tag='rvv'+suffix
  run('unit-'+tag,['python3',PKG/'proof/gen_units.py','--lib',LIB,'--isa','rvv','--vlen',v,'--lowered',rr/'f32-vmulc.Bopt-rvv.lowered.c','--out',rd/('unit-'+tag)])
  frontend(tag,'C22Layoutrvv'+str(v))
  tag='spec'+suffix
  run('unit-'+tag,['python3',PKG/'proof/gen_spec.py','--vlen',v,'--neon',rd/'unit-neon/kernel.c','--rvv',rd/('unit-rvv'+suffix)/'kernel.c','--out',rd/('unit-'+tag)])
  frontend(tag)
 status['gates']['all_profile_frontends_and_b1']=True
 run('contract-equality',['python3',PKG/'proof/contract_gate.py','--run-dir',rd,'--lib',LIB]);status['gates']['full_contracts_mutations_call_closure']=True
 if a.until=='prepare':status['rc']=3
 else:
  units=[('neon',128),('rvv',128),('rvv',256),('rvv',512),('spec',128),('spec',256),('spec',512)]
  for isa,v in units:
   tag=isa+('' if v==128 else str(v))
   run('prove-'+tag,['python3',PKG/'proof/prove.py','--repo',ROOT,'--run-dir',rd,'--isa',isa,'--vlen',v,'--jobs',a.jobs,'--final'],seconds=7200,memory=68719476736)
   result=json.loads((rd/('unit-'+tag)/'proofs/status.json').read_text());assert result['rc']==0 and result['all_body_obligations_checked']
  status['gates']['all_kernel_and_equivalent_obligations_assumptions']=True
  run('originals-and-lowering-difftest',['python3',PKG/'difftest/run.py','--repo',ROOT,'--out',rd/'difftest','--jobs',a.jobs,'--neon-lower',nr,'--rvv-lower',rr],seconds=900)
  ds=json.loads((rd/'difftest/status.json').read_text());assert ds['regression_passed'] and ds['scenarios']==22 and ds['generated_wrapper_bodies_executed']
  assert all('-ffp-contract=off' in x['argv'] and '-fno-fast-math' in x['argv'] and '-O2' in x['argv'] for x in ds['commands'] if x['label'].startswith('build-'))
  status['gates']['original_and_generated_bodies_difftest']=True
  run('intrinsic-difftest',['python3',PKG/'difftest/intrinsics.py',rd/'intrinsics',rd],seconds=7100,memory=68719476736)
  ins=json.loads((rd/'intrinsics/status.json').read_text());assert ins['passed'] and ins['checked_model_files']==23 and ins['negative_controls_rejected']==2
  assert all('-ffp-contract=off' in x['argv'] and '-fno-fast-math' in x['argv'] for x in ins['commands'] if x['label'].startswith('build-'))
  status['gates']['fresh_intrinsic_difftest_and_negative_controls']=True
  for rel,digest in ledger['package_sha256'].items():assert sha(PKG/rel)==digest,rel
  status.update(rc=0,passed=True,partial=False,whole_kernel_verified=True)
except Exception as e:status.update(rc=1,error=repr(e))
finally:save()
print(json.dumps({k:status[k] for k in ['rc','passed','partial','whole_kernel_verified','seconds']}),flush=True);sys.exit(status['rc'])
