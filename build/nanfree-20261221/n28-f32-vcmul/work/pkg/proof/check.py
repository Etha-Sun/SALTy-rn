#!/usr/bin/env python3
"""Fresh c28 replay. Partial stages never report successful verification."""
import argparse,hashlib,json,os,re,resource,shutil,subprocess,sys,time
sys.dont_write_bytecode=True
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser(description=__doc__);p.add_argument('--repo',type=Path);p.add_argument('--arm-root',type=Path,default=Path('/scratch/meridian/88/tools/armtools'));p.add_argument('--qemu72-dir',type=Path,default=Path('/scratch/meridian/88/tools/lean/build/nanfree-20261221/shared/qemu-7.2'));p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--jobs',type=int,default=32);p.add_argument('--stage',choices=['prepare','all'],default='all');a=p.parse_args()
assert a.jobs in (8,32)
assert a.stage!='all' or a.jobs==32
root=a.repo or os.environ.get('VEKTO_REPO')
if not root:root=next((d for d in [*PKG.parents,Path.cwd(),*Path.cwd().parents] if (d/'.local/qcp/env-exec.sh').exists()),None)
assert root,'Pass --repo or set VEKTO_REPO to the configured toolchain repository.'
ROOT=Path(root).resolve();LIB=ROOT/'build/e2e3-workers-20261106/intrinsics-v1.7.4';ENV=ROOT/'.local/qcp/env-exec.sh';TOOL=PKG/'tools-vendor/rvv_ptr_lower'
ARM=a.arm_root.resolve();Q72=a.qemu72_dir.resolve()
rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
# a13 relocation: zig and QEMU live under armtools, QEMU 7.2 under the shared directory, XNNPACK 867d5a34 headers inside the package.
# The rule tool and the differential harness look for them under repo-relative paths, so give them a symlink root.
SH=rd/'toolroot';TL=SH/'research/sol-pipeline-comparison-20261030/tools';TL.mkdir(parents=True)
for _n in ['ziglang','qemu-11.1.3-dl']:(TL/_n).symlink_to(ARM/_n)
for _n in ['qemu-aarch64-static','qemu-riscv64-static']:(TL/_n).symlink_to(Q72/_n)
(SH/'benchmark').mkdir();(SH/'benchmark/XNNPACK').symlink_to(PKG/'deps/xnnpack-867d5a34')
start=time.monotonic();status=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,commands=[],gates={},rc=1,passed=False,partial=True,whole_kernel_verified=False)
env=dict(os.environ,RVV_PTR_LOWER_REPO=str(SH),PYTHONDONTWRITEBYTECODE='1',ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def save():
 status['seconds']=time.monotonic()-start;status['children_maxrss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss
 (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
def run(label,argv,seconds=900,memory=34359738368,expected=0):
 cmd=['timeout',str(seconds),'prlimit',f'--as={memory}','--',*map(str,argv)]
 cwd=rd/'cwd'/label;cwd.mkdir(parents=True,exist_ok=True);t=time.monotonic();before=resource.getrusage(resource.RUSAGE_CHILDREN)
 z=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,env=env);after=resource.getrusage(resource.RUSAGE_CHILDREN)
 (rd/(label+'.log')).write_text(z.stdout+z.stderr)
 status['commands'].append(dict(label=label,argv=cmd,cwd=str(cwd),rc=z.returncode,seconds=time.monotonic()-t,timeout_seconds=seconds,memory_bytes=memory,children_maxrss_kib=after.ru_maxrss,children_user_seconds=after.ru_utime-before.ru_utime,children_system_seconds=after.ru_stime-before.ru_stime));save()
 if z.returncode!=expected:raise RuntimeError(f'{label}: rc={z.returncode}; see {label}.log')
 print(label,'passed',flush=True);return z.stdout+z.stderr
base=[]
for physical,logical in [('rvv','VektoRvv'),('neon','NeonLib'),('own','C28'),('strat','C28Strategies'),('nstrat','NeonStrategies')]:
 d=rd/physical;d.mkdir();base+=['-Q',d,logical]
def coq(label,file,extra=()):return run(label,[ENV,*flags,*base,*extra,file])
try:
 ledger=json.loads((PKG/'ledger.json').read_text())
 for rel,h in ledger['package_sha256'].items():assert sha(PKG/rel)==h,rel
 actual={str(p.relative_to(PKG))for p in PKG.rglob('*')if p.is_file()and p.name!='ledger.json'}
 assert actual==set(ledger['package_sha256']),sorted(actual^set(ledger['package_sha256']))
 for rel,h in ledger['dependency_sha256'].items():assert sha((SH if rel.startswith('research/sol-pipeline-comparison-20261030/tools/') else ROOT)/rel)==h,rel
 for name,h in ledger['system_tools_sha256'].items():assert sha(Path(shutil.which(name)).resolve())==h,name
 for rel,h in ledger['library_sha256'].items():assert sha(LIB/rel)==h,rel
 # a13: Coq `.lia.cache` tactic-cache files listed in the library manifest are absent from the checked-out library (they are runtime caches, not inputs);
 # tolerate exactly those listed-but-absent files, never a missing or modified ordinary file.
 MISSING_CACHES={'hvx/build/.lia.cache','hvx/coq/.lia.cache','hvx/crosscheck/avxx/.lia.cache','hvx/crosscheck/w06/.lia.cache'}
 for line in (LIB/'SHA256SUMS-v174').read_text().splitlines():
  h,rel=line.split(None,1);rel=rel.strip()
  if rel.endswith('.lia.cache') and not (LIB/rel).exists():
   assert rel in MISSING_CACHES,rel;continue
  assert sha(LIB/rel)==h,rel
 for path in list((PKG/'proof/coq').glob('*.v'))+list((PKG/'proof/manual').glob('*.inc'))+list((PKG/'proof/strategies').glob('*.v')):
  assert not re.search(r'(?m)^\s*(?:Axiom|Parameter|Admitted)\b|\badmit\b|\baddr_of_arrow_field_inv\b|\btimeout\s+\d',path.read_text()),path
 for path in list((PKG/'impl').glob('*.c'))+list((PKG/'spec').glob('*.c'))+[PKG/'spec.c']:
  assert path.read_text().isascii(),path
 assert ledger['compile_flags']==['-O2','-ffp-contract=off','-fno-fast-math']
 for rel,h in ledger['frozen_sources_sha256'].items():assert sha(PKG/rel)==h,rel
 for rel,h in ledger['tool_sha256'].items():assert sha(PKG/rel)==h,rel
 status['gates']['identity']=True
 for name in ['RvvModel','RvvNan']:
  shutil.copyfile(LIB/f'rvv/{name}.v',rd/f'rvv/{name}.v');coq('lib-'+name,rd/f'rvv/{name}.v')
 for name in ['NeonLib','NeonLibFacts']:
  shutil.copyfile(LIB/f'neon/{name}.v',rd/f'neon/{name}.v');coq('lib-'+name,rd/f'neon/{name}.v')
 for name in ['Model','FloatComm','Numeric','Blocks','Neon','Address','Memory','Observation','SpecMemory','Witness']:
  src=PKG/'proof/coq'/(name+'.v')
  shutil.copyfile(src,rd/'own'/src.name);coq('coq-'+src.stem,rd/'own'/src.name)
 for stem,where,namespace,folder in [('c28_array',PKG/'proof/strategies','C28Strategies','strat'),('neon_array',LIB/'neon/strategies','NeonStrategies','nstrat')]:
  run('generate-'+stem,[ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(where/(stem+'.strategies')),'--coq-output-dir='+str(rd/folder),'--coq-logic-path='+namespace],memory=68719476736)
  text=(where/(stem+'_strategy_proof.v')).read_text().replace('From neon_array Require Import','From NeonStrategies Require Import')
  (rd/folder/(stem+'_strategy_proof.v')).write_text(text)
  for part in ['goal','proof']:coq(stem+'-'+part,rd/folder/(stem+'_strategy_'+part+'.v'))
 nr=rd/'lower-neon';nr.mkdir();rr=rd/'lower-rvv'
 prelude='''#include "@LIB@/neon/neon_types.h"
typedef unsigned long long uintptr_t;
#define NULL ((void*)0)
#define XNN_OOB_READS
#define XNN_UNLIKELY(x) (x)
#define assert(x) qcp_assert(x)
struct xnn_f32_default_params { char unused; };
void qcp_assert(int);
float32x4_t vld1q_f32(const float*);
float32x4_t vmulq_f32(float32x4_t,float32x4_t);
float32x4_t vmlaq_f32(float32x4_t,float32x4_t,float32x4_t);
float32x4_t vmlsq_f32(float32x4_t,float32x4_t,float32x4_t);
float32x2_t vget_low_f32(float32x4_t);
float32x2_t vget_high_f32(float32x4_t);
void vst1q_f32(float*,float32x4_t);
void vst1_f32(float*,float32x2_t);
void vst1_lane_f32(float*,float32x2_t,int);
#include "@SOURCE@"
'''.replace('@LIB@',str(LIB)).replace('@SOURCE@',str(PKG/'impl/f32-vcmul.A-neon.c'))
 (nr/'parser.c').write_text(prelude)
 run('neon-parser-cpp',['gcc','-E','-P','-CC','-nostdinc',nr/'parser.c','-o',nr/'unit.i'])
 run('lower-neon',['python3',TOOL/'rvv_ptr_lower.py',nr/'unit.i','--isa','neon','--preprocessed','--config',TOOL/'config-neon-xc.json','--entry','test_neon','--out-dir',nr])
 run('lower-rvv',['python3',TOOL/'rvv_ptr_lower.py',PKG/'impl/f32-vcmul.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rr])
 for isa,v in [('neon',128),('rvv',128),('rvv',256),('rvv',512)]:
  tag=isa+str(v);unit=rd/tag
  lower=nr/'unit.normalized.c' if isa=='neon' else rr/'f32-vcmul.Bopt-rvv.lowered.c'
  run('unit-'+tag,['python3',PKG/'proof/gen_units.py','--lib',LIB,'--isa',isa,'--vlen',v,'--lowered',lower,'--out',unit])
  extra=[]
  if isa=='rvv':
   extra=['-Q',unit/'layout',f'C28Layout{v}'];coq(tag+'-layout',unit/'layout/Layout.v',extra)
  run(tag+'-cpp',['gcc','-E','-P','-CC','-nostdinc',unit/'kernel.c','-o',unit/'flat.c'])
  argv=[ENV,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(unit/'flat.c'),'--coq-output-dir='+str(unit/'qcp'),'--coq-logic-path=C28'+tag,'-slp',PKG/'proof/strategies','C28Strategies']
  if isa=='neon':argv+=['-slp',LIB/'neon/strategies','NeonStrategies']
  run(tag+'-qcp',argv,memory=68719476736)
  result=run(tag+'-b1',['python3',PKG/'tools/scan_goal.py',unit/'qcp/flat_goal.v']);assert '0 VCs with duplicate-address LHS' in result
  coq(tag+'-goal',unit/'qcp/flat_goal.v',[*extra,'-Q',unit/'qcp','C28'+tag])
 status['gates']['all_frontends']=True
 run('spec-frontends',['python3',PKG/'proof/front_spec.py','--repo',ROOT,'--run-dir',rd],seconds=1800,memory=68719476736,expected=3)
 run('contract-equality-mutations-closure',['python3',PKG/'proof/audit_contracts.py','--lib',LIB,'--run-dir',rd])
 assert json.loads((rd/'contract-audit/status.json').read_text())['passed']
 status['gates']['verbatim_contracts_mutations_call_closure']=True
 allowed={x.split('#')[0].strip()for x in(ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines()if x.split('#')[0].strip()}
 checks=['Require C28.Model C28.Numeric C28.Neon C28.Blocks C28.Memory C28.Observation C28.SpecMemory C28.Witness.']
 targets=['Model.cm_piece_append','Model.fp_eqv_app','Model.fp_eqv_cm_app','Numeric.nl_mul_rv','Numeric.nl_add_rv','Numeric.nl_sub_rv','Numeric.rv_mul_cong','Numeric.rv_add_cong','Numeric.rv_sub_cong','Numeric.rv_mul_comm','Numeric.rv_add_comm','Numeric.mul_rel_lane','Numeric.mls_rel_lane','Numeric.mla_rel_lane','Numeric.mls_rel_rng','Numeric.mla_rel_rng','Neon.real_lane','Neon.imag_lane','Neon.neon_real_slice','Neon.neon_imag_slice','Blocks.rvv_real_block','Blocks.rvv_imag_block','Blocks.join_cm_block','Memory.merge_output','Memory.vcmul_full_index_valid','Memory.vcmul_undef_index_valid','Memory.vcmul_uintptr_add','SpecMemory.fp_eqv_zlength','SpecMemory.cm_cmp_one','Observation.nan_eqv_observed','Observation.fp_eqv_outputs_related','Observation.cm_fp_eqv_related','Witness.spec_witness']
 checks += ['Print Assumptions C28.'+t+'.'for t in targets]
 (rd/'own/Assumptions.v').write_text('\n'.join(checks)+'\n')
 txt=coq('numeric-assumptions',rd/'own/Assumptions.v')
 used=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',txt,re.M))-{'Axioms'}
 assert not used-allowed,sorted(used-allowed)
 assert txt.count('Axioms:')+txt.count('Closed under the global context')==len(targets)
 status['gates']['numeric_witness_assumptions']=True
 status['rc']=3
 if a.stage=='all':
  allstats={}
  for isa,v in [('neon',128),('rvv',128),('rvv',256),('rvv',512),('spec',128),('spec',256),('spec',512)]:
   tag=isa+str(v)
   run('prove-'+tag,['python3',PKG/'proof/prove.py','--repo',ROOT,'--run-dir',rd,'--isa',isa,'--vlen',v,'--jobs',a.jobs,'--attempt','final','--final'],seconds=7100,memory=68719476736)
   st=json.loads((rd/tag/'proofs/final/status.json').read_text())
   assert st['all_body_obligations_checked'] and st['rc']==0
   allstats[tag]=dict(obligations=st['total'],assumption_blocks=st['assumption_blocks'])
  status['gates']['complete_bodies_comparators_and_strategies']=allstats
  run('originals-and-lowered-difftest',['python3',PKG/'difftest/run.py','--repo',SH,'--run-dir',rd/'difftest','--jobs',a.jobs,'--neon-lower',nr,'--rvv-lower',rr],seconds=1800,expected=3)
  ds=json.loads((rd/'difftest/status.json').read_text())
  assert ds['regression_passed'] and ds['scenarios']==22 and ds['generated_copy_bodies_executed'] and ds['comparator_original_body_executed'] and ds['comparator_mutation_rejected_in_c']
  assert all(c['non_nan_differences']==0 and c['bit_differences']>0 for c in ds['comparison'].values())
  for c in ds['commands']:
   if c['label'].startswith('build-'):assert all(f in c['argv']for f in ledger['compile_flags'])
  status['gates']['fresh_original_counterexample_lowering_oracle_and_negative_control']=True
  for rel,h in ledger['package_sha256'].items():assert sha(PKG/rel)==h,rel
  status.update(rc=0,passed=True,partial=False,whole_kernel_verified=True)

except Exception as e:
 import traceback;status.update(rc=1,error=repr(e),trace=traceback.format_exc())
finally:save()
print(json.dumps({k:status[k] for k in ['rc','partial','whole_kernel_verified','seconds']}),flush=True)
sys.exit(status['rc'])
