"""Complete fresh gate: every C body/profile and checked dependency is required."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean')
LIB=REPO/'build/e2e3-workers-20261106/intrinsics-v1.6';RULE=PKG/'tools/rvv_ptr_lower'
EXPECTED='c7b58c173bf6c367f28de348731e5244a2b9bb4300f4c2efdf711357698c843f'
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):return json.loads(Path(p).read_text())
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=Path,required=True)
 a=p.parse_args()
 if a.jobs!=32:p.error('--jobs 32 is required')
 rd=a.run_dir.resolve()
 if rd.exists() and any(rd.iterdir()):p.error('run-dir must be empty')
 rd.mkdir(parents=True,exist_ok=True);start=time.time();rc=1
 st={'argv':[sys.executable]+sys.argv,'cwd':str(Path.cwd()),'jobs':32,'run_dir':str(rd),
     'partial':True,'passed':False,'kernel_proved':False,'gates':[],'commands':[],
     'limits':{'coqc_memory_GiB':16,'coqc_workers':32,'aggregate_coqc_GiB':512,'coqc_seconds':900},
     'pending':['fresh complete gate'],'started':start}
 env=dict(os.environ,RVV_PTR_LOWER_REPO=str(REPO),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-cache'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'))
 def save():
  st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def gate(name,ok,detail=None):
  st['gates'].append({'name':name,'ok':bool(ok),'detail':detail});print(('PASS ' if ok else 'FAIL ')+name,flush=True);save()
  if not ok:raise RuntimeError(name+': '+str(detail))
 def run(label,cmd,expected=0,timeout=1200):
  cmd=list(map(str,cmd));t=time.time();st['active']={'label':label,'argv':cmd,'started':t};save()
  try:
   r=subprocess.run(cmd,cwd=PKG.parent,capture_output=True,text=True,timeout=timeout,env=env)
   code=r.returncode;out=r.stdout+r.stderr
  except subprocess.TimeoutExpired:code=124;out='outer gate-step timeout\n'
  (rd/(label+'.log')).write_text(out)
  st.pop('active',None)
  st['commands'].append({'label':label,'argv':cmd,'rc':code,'expected_rc':expected,'seconds':time.time()-t})
  gate(label,code==expected,'see '+label+'.log');return out
 def component(path,fields=None):
  x=read(path/'status.json');ok=x.get('passed') and not x.get('partial',False)
  if fields is not None:ok=ok and x.get('fields')==fields and x.get('interface_compiled') and x.get('assumptions_checked') and len(x['results'])==fields and all(r['rc']==0 for r in x['results'])
  gate('complete '+str(path.relative_to(rd)),ok);return x
 def pins_check(label,table):
  bad=[]
  for name,digest in table.items():
   q=Path(name);q=q if q.is_absolute() else PKG/q
   if '/kernels/target/' in str(q):raise RuntimeError('forbidden input path in pins')
   if not q.is_file() or sha(q)!=digest:bad.append(name)
  gate(label,not bad,bad[:12])
 def b1(label,path):
  out=run('b1-'+label,[sys.executable,PKG/'proof/scan_goal.py',path])
  arr=run('b1-arrays-'+label,[sys.executable,PKG/'proof/scan_arrays.py',path])
  gate('B1 no exact array-base/whole-struct overlaps '+label,json.loads(arr)['bad_count']==0)
  gate('B1 no duplicate-address scalar/struct LHS '+label,'0 VCs with duplicate-address LHS' in out and re.search(r'TOTAL: [1-9][0-9]* VCs',out) is not None)
 try:
  ledger=read(PKG/'ledger.json');pins_check('package and direct tool pins',ledger['pins'])
  external=read(PKG/'proof/environment-pins.json')['files'];pins_check('pinned tool/framework/reference inputs',external)
  gate('v1.6 release manifest identity',sha(LIB/'SHA256SUMS')==EXPECTED)
  libpins={str(LIB/path):digest for digest,path in (l.split(maxsplit=1) for l in (LIB/'SHA256SUMS').read_text().splitlines())}
  pins_check('all published intrinsic library files',libpins)
  avail=int(next(l.split()[1] for l in Path('/proc/meminfo').read_text().splitlines() if l.startswith('MemAvailable:')))*1024
  gate('32 workers provisioned for 16 GiB each',avail>=512*1024**3,{'available_GiB':round(avail/1024**3,1),'budget_GiB':512})
  cov=json.loads(run('coverage',[sys.executable,PKG/'proof/coverage.py']))
  gate('all original intrinsic declarations covered',cov['required_count']==41 and cov['missing_count']==0)
  variants=rd/'variants';variants.mkdir();fixed=variants/'qu8-vadd-minmax.Bopt_fixed-rvv.c'
  run('repair-fuzz0',['patch','--batch','--fuzz=0','--no-backup-if-mismatch','-o',fixed,PKG/'impl/qu8-vadd-minmax.Bopt-rvv.c',PKG/'variants/Bopt_fixed-saturation.patch'])
  gate('V-003 exactly reproduced from frozen original and patch',fixed.read_bytes()==(PKG/'variants'/fixed.name).read_bytes())
  prep=rd/'preprocess';nout=rd/'lowered/neon';rout=rd/'lowered/rvv';fout=rd/'lowered/rvv-fixed';norm=nout/'input.normalized.c'
  prepare=[sys.executable,PKG/'proof/prepare_neon.py','--out-dir',prep,'--normalized',norm]
  run('prepare-neon',prepare)
  run('lower-neon',[sys.executable,RULE/'rvv_ptr_lower.py',prep/'input.i','--isa','neon','--preprocessed','--entry','test_neon','--config',RULE/'config-neon-xc.json','--out-dir',nout])
  run('prepare-neon-host',prepare)
  run('lower-bopt',[sys.executable,RULE/'rvv_ptr_lower.py',PKG/'impl/qu8-vadd-minmax.Bopt-rvv.c','--out-dir',rout])
  run('lower-fixed',[sys.executable,RULE/'rvv_ptr_lower.py',fixed,'--out-dir',fout])
  for old,new in [(PKG/'proof/lowered/neon-preprocessed',nout),(PKG/'proof/lowered/rvv',rout),(PKG/'proof/lowered/rvv-fixed',fout)]:
   for f in old.iterdir():
    if f.suffix in ('.c','.h'):gate('frozen rule output '+old.name+'/'+f.name,f.read_bytes()==(new/f.name).read_bytes())
  gate('frozen preprocessing input',(prep/'input.i').read_bytes()==(PKG/'proof/preprocess/neon/input.i').read_bytes())
  host=(prep/'host-kernel.c').read_text();harness=(PKG/'proof/cex/replay.c').read_text()
  gate('NEON host is exact lowered function',host.split('\n',1)[1]==norm.read_text()[norm.read_text().index('void test_neon('):])
  gate('generated copy bodies executed','#include KERNEL_FILE' in harness and str(nout/'qcp_neon_ptr_ops.h') in host and 'qcp_copy_uint8x8_t(' in host and 'qcp_p_copy_' in (fout/'qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c').read_text() and '#define qcp_copy_' not in harness+host)
  run('original-cex-fixed-regressions-witness',[sys.executable,PKG/'proof/cex/replay.py','--jobs',32,'--run-dir',rd/'replay','--neon-host',prep/'host-kernel.c','--rvv-lowered',rout/'qu8-vadd-minmax.Bopt-rvv.lowered.c','--fixed-source',fixed,'--fixed-lowered',fout/'qu8-vadd-minmax.Bopt_fixed-rvv.lowered.c'],3)
  rep=read(rd/'replay/status.json');gate('original counterexamples and repaired native outputs',rep.get('replay_passed') and len(rep['results'])==6 and all(x['fixed_equals_A'] and x['original_equals_lowered'] and x['fixed_original_equals_lowered'] for x in rep['results']))
  run('fresh-model-facts',[sys.executable,PKG/'proof/cex/check_models.py','--jobs',32,'--run-dir',rd/'models'],3)
  gate('fresh arithmetic and memory lemmas',read(rd/'models/status.json').get('arithmetic_proved'))
  for side in ('neon','rvv'):
   d=rd/('difftest-'+side);run('difftest-'+side,[sys.executable,PKG/f'proof/check_{side}_dt.py','--jobs',32,'--run-dir',d])
   x=component(d);gate(side+' negative observed-bit controls',len(x['negative_controls'])==(2 if side=='neon' else 6))
  run('all-six-qcp-units',[sys.executable,PKG/'proof/run_qcp.py','--jobs',32,'--run-dir',rd/'units'],3)
  q=read(rd/'units/status.json');gate('six complete C units generated',len(q['results'])==6 and all(x['rc']==0 for x in q['results']))
  st['kernel_interfaces']=[]
  for V in (128,256,512):
   for side in ('neon','rvv'):
    key=f'{side}{V}';unit=rd/'units'/key;ns=f'C13{side.title()}{V}';strategy=rd/'strategies'/key;proof=rd/'checked'/key
    run('strategy-'+key,[sys.executable,PKG/'proof/build_strategies.py','--strategies',unit/'c13.strategies','--namespace',ns,'--out-dir',strategy,'--jobs',32])
    sx=component(strategy);gate('strategy assumptions '+key,sx.get('assumptions_checked') and len(sx['results'])==29)
    b1(key,unit/'coq/kernel_goal.v');b1('strategy-'+key,strategy/'c13_strategy_goal.v')
    run('coq-'+key,[sys.executable,PKG/'proof/prove_unit.py','--goal',unit/'coq/kernel_goal.v','--c-unit',unit/'kernel.c','--namespace',ns,'--strategy-dir',strategy,'--models-dir',rd/'models','--out-dir',proof,'--jobs',32,'--coqc-timeout',900],timeout=1800)
    px=component(proof,152 if side=='neon' else 100);st['kernel_interfaces'].append({'side':side,'vlen':V,'fields':px['fields'],'raw_goal_sha256':px['goal_sha256'],'final_v_sha256':sha(proof/'Final.v')});save()
  specs=[]
  for V in (128,256,512):
   d=rd/f'bridge{V}';run('bridge-'+str(V),[sys.executable,PKG/'proof/run_bridge.py','--kernel-unit',rd/f'units/neon{V}/kernel.c','--vlen',V,'--models-dir',rd/'models','--run-dir',d,'--jobs',32],timeout=1800)
   component(d);component(d/'checked',14);b1('spec'+str(V),d/'coq/spec_goal.v');specs.append(d/'spec.c')
   audit=rd/f'audit{V}';run('contracts-call-closure-tokens-'+str(V),[sys.executable,PKG/'proof/audit_units.py','--neon-unit',rd/f'units/neon{V}/kernel.c','--rvv-unit',rd/f'units/rvv{V}/kernel.c','--spec-unit',d/'spec.c','--vlen',V,'--run-dir',audit]);component(audit)
  from audit_units import tokens,body
  gate('canonical spec ordinary C identical in all profiles',all(tokens(x.read_text())==tokens((PKG/'spec.c').read_text()) for x in specs))
  comp=rd/'bridge128/comparator.c';gate('native comparator is actual proved body',tokens(body(comp.read_text(),'compare_outputs'))==tokens(body(specs[0].read_text(),'compare_outputs')))
  exe=rd/'comparator';run('compile-original-comparator',['gcc','-std=c11','-O2','-ffp-contract=off','-DCOMPARATOR_FILE="'+str(comp)+'"',PKG/'proof/cex/comparator.c','-o',exe]);run('execute-original-comparator',[exe])
  run('spec-witness',[sys.executable,PKG/'proof/check_witness.py','--models-dir',rd/'models','--replay-dir',rd/'replay','--spec-units',*specs,'--run-dir',rd/'witness']);component(rd/'witness')
  bad=[]
  for f in [PKG/n for n in ledger['pins'] if not Path(n).is_absolute() and Path(n).suffix=='.v']:
   code=re.sub(r'\(\*.*?\*\)',' ',f.read_text(),flags=re.S)
   if re.search(r'\b(Admitted|Abort|Axiom|Parameter|addr_of_arrow_field_inv)\b|\btimeout\s+\d+',code):bad.append(str(f.relative_to(PKG)))
  gate('no proof placeholders, new axioms or tactical timeout',not bad,bad)
  pins_check('package unchanged throughout replay',ledger['pins']);pins_check('toolchain unchanged throughout replay',external);pins_check('intrinsic release unchanged throughout replay',libpins)
  gate('all 798 C VC fields and six strategy interfaces closed',sum(x['fields'] for x in st['kernel_interfaces'])+42==798)
  st.update(partial=False,passed=True,kernel_proved=True,pending=[],verdict='ORIGINAL_COUNTEREXAMPLE_AND_REPAIRED_CONDITIONAL_EQUIVALENCE',vlen_profiles=[128,256,512],actual_C_VC_fields=798,strategy_fields=174);rc=0
 except Exception as e:
  st['error']=str(e);st['verdict']='FAIL_OR_INCOMPLETE';print(str(e),file=sys.stderr,flush=True)
 finally:
  st['rc']=rc;st['gate_module_sha256']=sha(__file__);st['entry_sha256']=sha(PKG/'proof/check.py');st['ledger_sha256']=sha(PKG/'ledger.json');save()
 return rc
