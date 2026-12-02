#!/usr/bin/env python3
"""Fresh complete E1 c30 gate. A selected stage always returns PARTIAL (3)."""
import argparse,hashlib,json,os,pathlib,resource,re,shlex,shutil,subprocess,sys,time
import gates
PKG=pathlib.Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',type=pathlib.Path,required=True);p.add_argument('--repo',type=pathlib.Path);p.add_argument('--stage',choices=['goals','proofs','difftest']);a=p.parse_args();assert a.jobs in (8,32)
 root=(a.repo or (pathlib.Path(os.environ['VEKTO_REPO_ROOT']) if os.environ.get('VEKTO_REPO_ROOT') else next(x for x in PKG.parents if (x/'.local/qcp/runtime/coq-flags.json').is_file()))).resolve()
 rd=a.run_dir.resolve();assert not rd.exists() or not any(rd.iterdir()),'Run directory must be empty';rd.mkdir(parents=True,exist_ok=True)
 t0=time.monotonic();s=dict(argv=[sys.executable,*sys.argv],command_line=shlex.join([sys.executable,*sys.argv]),cwd=str(pathlib.Path.cwd()),jobs=a.jobs,passed=False,partial=True,whole_kernel_verified=False,intended_domain_verified=False,gates={},commands=[],blockers=[])
 env=dict(os.environ,VEKTO_REPO_ROOT=str(root),RVV_PTR_LOWER_REPO=str(root),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local'));units=rd/'units';models=rd/'models';proofs=rd/'proofs'
 def save():s['wall_seconds']=time.monotonic()-t0;(rd/'status.json').write_text(json.dumps(s,indent=2)+'\n')
 def run(label,argv,seconds=1800,mem=64,accept=(0,)):
  cmd=['timeout',str(seconds),'prlimit',f'--as={mem*2**30}','--',*map(str,argv)];t=time.monotonic();r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,env=env)
  (rd/(label+'.log')).write_text(r.stdout+r.stderr);s['commands'].append(dict(label=label,argv=cmd,command_line=shlex.join(cmd),cwd=str(rd),rc=r.returncode,wall_seconds=time.monotonic()-t,timeout_seconds=seconds,memory_gib=mem,maxrss_children_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss));save();assert r.returncode in accept,(label,r.returncode)
  return r
 def identity():
  files={str(x.relative_to(PKG)):x for x in PKG.rglob('*') if x.is_file() and x.name!='ledger.json' and '__pycache__' not in x.parts and x.suffix!='.pyc'}
  assert set(files)==set(ledger['package_sha256']),'Package inventory drift'
  for group in ['package_sha256','frozen_sources_sha256','tool_sha256']:
   for rel,h in ledger[group].items():assert sha(PKG/rel)==h,(group,rel)
  for rel,h in ledger['library']['sha256'].items():assert sha(lib/rel)==h,rel
  for rel,h in json.loads((lib/'MANIFEST-v176.json').read_text())['sources'].items():assert sha(lib/rel)==h,rel
  for rel,h in ledger['external_sha256'].items():assert sha(root/rel)==h,rel
  for name,h in ledger['path_tools_sha256'].items():assert sha(pathlib.Path(shutil.which(name)))==h,name
  for n,h in {'A-neon':'a75d758b09191348703e2f70f4cbb3432bc48dc4','Bopt-rvv':'672c01bb27b63a3ad206449b168f67bdd983bf5b','harness':'33cee82c9425235e6e885f122c8fae3a3a4a888a'}.items():
   data=(PKG/f'impl/u8-vclamp.{n}.c').read_bytes();assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==h,n
  assert ledger['compile_flags']==['-O2','-static','-ffp-contract=off']
  for x in (PKG/'tools-vendor').rglob('*'):assert not x.is_symlink(),str(x)
  for x in [*(PKG/'proof/coq').glob('*.v'),*(PKG/'proof/manual').rglob('*.inc')]:
   text=re.sub(r'\(\*.*?\*\)','',x.read_text(),flags=re.S);assert not re.search(r'\b(?:Axiom|Parameter|Admitted|admit|Abort)\b|\btimeout\s+\d|addr_of_arrow_field_inv',text),str(x)
  for x in PKG.rglob('*'):
   if x.suffix in ('.c','.h','.patch'):assert not re.search('[\u4e00-\u9fff]',x.read_text()),str(x)
 try:
  ledger_hash=sha(PKG/'ledger.json');s['ledger_sha256']=ledger_hash;ledger=json.loads((PKG/'ledger.json').read_text());lib=root/ledger['library']['repository_relative'];identity();s['gates']['identity']=True
  original=(PKG/'impl/u8-vclamp.Bopt-rvv.c').read_text();fixed=original.replace('    uint8_t min;','    uint32_t min;').replace('    uint8_t max;','    uint32_t max;');assert fixed==(PKG/'variants/u8-vclamp.Bopt_fixed-rvv.c').read_text()
  approval=ledger['approved_variant'];assert approval['changed_c_lines']==2
  for rel,h in approval['sha256'].items():assert sha(PKG/rel)==h,rel
  patchdir=rd/'patch';(patchdir/'impl').mkdir(parents=True);shutil.copyfile(PKG/'impl/u8-vclamp.Bopt-rvv.c',patchdir/'impl/u8-vclamp.Bopt-rvv.c')
  run('patch-fuzz0',['patch','--batch','--fuzz=0','-p1','-d',patchdir,'-i',PKG/'variants/Bopt_fixed-params.patch']);assert (patchdir/'impl/u8-vclamp.Bopt-rvv.c').read_text()==fixed;s['gates']['approved_two_line_patch']=True
  nd=rd/'lower-neon';nd.mkdir();run('neon-cpp',['gcc','-E','-P','-CC','-nostdinc',PKG/'contracts/neon_unit.c','-o',nd/'unit.i']);tool=PKG/'tools-vendor/rvv_ptr_lower'
  run('lower-neon',['python3',tool/'rvv_ptr_lower.py',nd/'unit.i','--isa','neon','--preprocessed','--config',tool/'config-neon-xc.json','--entry','test_neon','--out-dir',nd]);rv=rd/'lower-rvv'
  run('lower-rvv',['python3',tool/'rvv_ptr_lower.py',PKG/'variants/u8-vclamp.Bopt_fixed-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rv]);s['gates']['pinned_lowering']=True
  run('models',['python3',PKG/'proof/build_models.py','--repo',root,'--library',lib,'--run-dir',models,'--jobs',a.jobs],seconds=3600)
  if a.stage!='difftest':
   run('units',['python3',PKG/'proof/gen_units.py','--library',lib,'--neon',nd/'unit.normalized.c','--rvv',rv/'u8-vclamp.Bopt_fixed-rvv.lowered.c','--out',units])
   for v in (128,256,512):run('spec-unit-'+str(v),['python3',PKG/'proof/gen_spec.py','--vlen',v,'--neon',units/'neon/kernel.c','--rvv',units/f'rvv{v}/kernel.c','--out',units/f'spec{v}'])
   isas=['neon','rvv128','rvv256','rvv512','spec128','spec256','spec512']
   run('symbolic',['python3',PKG/'proof/run_symbolic.py','--repo',root,'--library',lib,'--units',units,'--jobs',a.jobs,'--isas',*isas],seconds=3600)
   run('goal-types',['python3',PKG/'proof/type_goals.py','--repo',root,'--libs',models,'--units',units,'--jobs',a.jobs,'--isas',*isas],seconds=3600);s['gates']['all_bodies_symbolic_and_typed']=True
   s['contracts_and_closure']=gates.contracts_and_closure(PKG,lib,units);s['gates']['exact_contracts_mutations_and_call_closure']=True
   run('b1-scan',['python3',PKG/'tools/scan_goal.py',*[units/isa/'qcp/kernel_goal.v' for isa in isas]])
   text=(rd/'b1-scan.log').read_text();m=re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files',text);assert m and int(m[1])>0 and int(m[2])>0 and int(m[3])==0 and int(m[4])==7;s['b1_summary']=[int(m[i])for i in range(1,5)];s['gates']['b1_scan']=True
   if a.stage=='goals':s['exit_code']=3;return 3
   for isa in isas:run('proofs-'+isa,['python3',PKG/'proof/prove_vcs.py','--repo',root,'--lib-run',models,'--unit',units/isa/'qcp','--isa',isa,'--out',proofs/isa,'--jobs',a.jobs],seconds=7000)
   run('certificates',['python3',PKG/'proof/check_certificates.py','--repo',root,'--models',models,'--units',units,'--proofs',proofs,'--run-dir',rd/'certificates','--isas',*isas],seconds=3600)
   s['certificates']=json.loads((rd/'certificates/status.json').read_text());assert s['certificates']['passed'];s['gates']['all_vcs_modules_and_assumptions']=True
   assert all(any(x['name'].startswith('c30_witness_') for x in json.loads((proofs/f'spec{v}/status.json').read_text())['results']) for v in (128,256,512));s['gates']['concrete_witness_checked']=True
   if a.stage=='proofs':s['exit_code']=3;return 3
  def component(label,make,accept=(0,)):
   for attempt in (1,2):
    target=rd/(label+'-'+str(attempt))
    try:run(label+'-'+str(attempt),make(target),seconds=3600,accept=accept);return target
    except AssertionError:
     # Retry only the documented sporadic QEMU 7.2 signal, preserving every attempt.
     records=[]
     for f in target.rglob('status.json'):
      try:records+=json.loads(f.read_text()).get('commands',[])
      except (ValueError,OSError):pass
     transient=any(x.get('rc')==-11 and any('qemu-' in str(z) and str(z).endswith('-static') for z in x.get('argv',[])) for x in records)
     assert transient and attempt==1,'component failed (or repeated QEMU 7.2 signal): '+label
  dt=component('kernel-difftest',lambda d:['python3',PKG/'difftest/run.py','--repo',root,'--run-dir',d,'--neon-lowered',nd,'--rvv-lowered',rv]);ds=json.loads((dt/'status.json').read_text());assert all(ds[x]for x in ['passed','original_layout_counterexample','original_order_counterexample','copy_helpers_original_body_executed','comparator_original_body_executed','concrete_witness_reproduced','generated_copy_provider_checks']);s['gates']['fresh_kernel_counterexamples_variant_lowering_witness_comparator']=True
  for isa in ['neon','rvv']:
   d=component('intrinsics-'+isa,lambda d:['python3',PKG/f'difftest/intrinsics_{isa}.py','--repo',root,'--coq-lib',models,'--run-dir',d,'--jobs',a.jobs,*(['--lowered',rv]if isa=='rvv'else[])]);assert json.loads((d/'status.json').read_text())['passed']
  mix=component('mixed-load',lambda d:['python3',lib/'check.py','--jobs',a.jobs,'--stage','additive','--run-dir',d],accept=(3,));ms=json.loads((mix/'status.json').read_text());assert ms['rc']==3 and not ms['complete'] and not ms.get('error');coverage=json.loads((mix/'coverage-v176.json').read_text());assert coverage['cases']>0 and coverage['known_lengths']==list(range(9)) and len(coverage['negative_controls'])==3;s['mixed_coverage']=coverage;s['gates']['fresh_intrinsics_models_and_negatives']=True
  identity();assert sha(PKG/'ledger.json')==ledger_hash;s['gates']['end_identity']=True
  if a.stage:s['exit_code']=3;return 3
  assert all(s['gates'].values());s.update(passed=True,partial=False,whole_kernel_verified=True,intended_domain_verified=True,exit_code=0);return 0
 except Exception as e:s.update(error=repr(e),exit_code=1);print(repr(e),file=sys.stderr);return 1
 finally:save()
if __name__=='__main__':raise SystemExit(main())
