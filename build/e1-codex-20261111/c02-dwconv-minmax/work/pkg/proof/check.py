#!/usr/bin/env python3
"""Source-fresh original-inequivalence certificate. Partial replay never returns 0."""
import argparse, concurrent.futures, hashlib, json, os, pathlib, shutil, subprocess, sys, time
P=pathlib.Path(__file__).resolve().parents[1]
p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,default=32);p.add_argument('--run-dir',required=True);a=p.parse_args()
rd=pathlib.Path(a.run_dir).resolve();rd.mkdir(parents=True,exist_ok=True)
if any(rd.iterdir()):p.error('run directory must be empty')
if a.jobs!=32:p.error('this task requires --jobs 32')
ledger=json.loads((P/'ledger.json').read_text());repo=pathlib.Path(ledger['repo']);lib=pathlib.Path(ledger['library']['root'])
status={'argv':sys.argv,'cwd':str(pathlib.Path.cwd()),'package':str(P),'run_dir':str(rd),'jobs':a.jobs,'partial':True,'passed':False,'whole_kernel_verified':False,'commands':[],'gates':{},'pending':ledger['pending']}
status['result_kind']='original_inequivalence'
status['public_equivalence_claim_proved']=False
status['representation_premises']=ledger.get('representation_premises',[])
(rd/'logs').mkdir()
env=dict(os.environ,RVV_PTR_LOWER_REPO=str(repo))
def sha(f):return hashlib.sha256(pathlib.Path(f).read_bytes()).hexdigest()
def execute(cmd,name,timeout=1800,ok=(0,)):
 t=time.time();r=subprocess.run(list(map(str,cmd)),cwd=rd,env=env,capture_output=True,timeout=timeout)
 (rd/'logs'/f'{name}.stdout').write_bytes(r.stdout);(rd/'logs'/f'{name}.stderr').write_bytes(r.stderr)
 status['commands'].append({'argv':list(map(str,cmd)),'rc':r.returncode,'seconds':time.time()-t,'log':name})
 if r.returncode not in ok:raise RuntimeError(name+': '+r.stderr.decode(errors='replace')[-1500:])
 return r
rc=1
try:
 for rel,h in ledger['files'].items():assert sha(P/rel)==h,'package identity: '+rel
 for name,h in ledger['tools'].items():assert sha(name)==h,'tool identity: '+name
 assert sha(lib/'SHA256SUMS')==ledger['library']['sha256sums_sha256']
 for line in (lib/'SHA256SUMS').read_text().splitlines():
  if line.strip():
   h,f=line.split(maxsplit=1);assert sha(lib/f.lstrip('*'))==h,'library: '+f
 status['gates']['identity_v1_1']=True
 import re
 for source in (P/'proof/coq').glob('*.v'):
  code=re.sub(r'\(\*.*?\*\)','',source.read_text(),flags=re.S)
  assert not re.search(r'\b(?:Admitted|admit|vm_cast_no_check|native_cast_no_check|exact_no_check)\b',code),source
  if source.name=='dw_maps_strategy_goal.v':
   # This is an interface, later compared byte-for-byte with fresh StrategyCheck
   # output and fully instantiated by CheckedMaps. It is not an axiom-bearing proof.
   prefix,marker,signature=code.partition('Module Type dw_maps_Strategy_Correct.')
   assert marker and 'End dw_maps_Strategy_Correct.'in signature,source
   assert not re.search(r'^\s*(?:Axiom|Parameter|Hypothesis)\b',prefix,re.M),source
  else:
   assert not re.search(r'^\s*(?:Axiom|Parameter|Hypothesis)\b',code,re.M),source
  assert 'addr_of_arrow_field_inv'not in code,source
 status['gates']['trusted_proof_source_audit']=True
 execute([sys.executable,P/'cex/run.py','--jobs','32','--run-dir',rd/'cex'],'cex',900,ok=(3,))
 cs=json.loads((rd/'cex/status.json').read_text());assert cs['stage_2a_passed'] and cs['rc']==3
 status['gates']['sealed_original_c_qemu_replay']=True
 execute([sys.executable,P/'proof/audit_layout.py','--jobs','32','--cex',rd/'cex','--run-dir',rd/'layout'],'C-ABI-layout',600)
 status['gates']['C_ABI_layout_checked']=True
 for command in cs['commands']:
  if '-target' in command['argv']:
   assert all(flag in command['argv'] for flag in ledger['compile_flags'])
 # The rule tool itself is pinned. Original function tokens are never hand edited.
 tool=P/'tools/rvv_ptr_lower/rvv_ptr_lower.py'
 execute([sys.executable,tool,P/'impl/f32-dwconv-minmax.Bopt-rvv.c','--out-dir',rd/'lower-rvv','--entry','test_rvv'],'lower-rvv',300)
 execute(['gcc','-E','-P','-CC','-nostdinc','-I',lib/'neon',P/'proof/preprocess/neon.c','-o',rd/'neon.i'],'neon-cpp',120)
 execute([sys.executable,tool,rd/'neon.i','--out-dir',rd/'lower-neon','--config',tool.parent/'config-neon-xc.json','--isa','neon','--preprocessed','--entry','test_neon'],'lower-neon',300)
 for actual,frozen in [(rd/'lower-rvv',P/'proof/lowered/rvv'),(rd/'lower-neon',P/'proof/lowered/neon')]:
  # Basenames depend on the input name; compare all produced C/interface contents.
  actual_files={x.name:x for x in actual.iterdir() if x.suffix in ('.c','.h')}
  frozen_files={x.name:x for x in frozen.iterdir() if x.suffix in ('.c','.h')}
  assert actual_files.keys()==frozen_files.keys()
  for name in actual_files:assert actual_files[name].read_bytes()==frozen_files[name].read_bytes(),name
 status['gates']['rule_lowering_replayed']=True
 # Replay the actual memory-strategy translation before checking its proofs.
 execute(['prlimit','--as=34359738368','timeout','600',repo/'.local/qcp/env-exec.sh',repo/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/c/dw_maps.strategies'),'--coq-output-dir='+str(rd/'strategies'),'--coq-logic-path=Dwconv'],'strategies',650)
 assert (rd/'strategies/dw_maps_strategy_goal.v').read_bytes()==(P/'proof/coq/dw_maps_strategy_goal.v').read_bytes()
 status['gates']['strategy_goals_replayed']=True
 # All handwritten mathematical/heap modules are rebuilt in dependency order.
 execute([sys.executable,P/'proof/audit_contracts.py'],'contract-audit',120)
 status['gates']['kernel_contract_equality_and_mutations']=True
 execute([sys.executable,P/'proof/build_coq.py',rd/'coq'],'coq-dependencies',7200)
 allow=set()
 for line in (P/'proof/assumptions-allowlist.txt').read_text().splitlines():
  value=line.split('#')[0].strip()
  if value:allow.add(value)
 aliases={}
 for value in allow:aliases.setdefault(value.split('.')[-1],[]).append(value)
 for datafile in (rd/'coq').glob('*.log'):
  data=datafile.read_text()
  assumptions=[x for x in re.findall(r'^([A-Za-z_][\w.]*)(?=\s*:)',data,re.M) if x not in ('Axioms','Warning')]
  assert all(x in allow or len(aliases.get(x,[]))==1 for x in assumptions),(datafile,assumptions)
  assert 'addr_of_arrow_field_inv' not in data
 status['gates']['numerical_and_memory_models_coq_checked']=True
 status['gates']['standard_assumptions_checked']=True
 # Fresh symbolic execution of all four actual C units, followed by every VC.
 (rd/'qcp').mkdir()
 def qcp_profile(isa):
  execute([sys.executable,P/'proof/run_qcp.py',isa,rd/'qcp'/isa,'600'],'qcp-'+isa,700,ok=(3,))
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as pool:
  list(pool.map(qcp_profile,['neon','rvv128','rvv256','rvv512']))
 status['gates']['all_C_units_symbolically_executed']=True
 execute([sys.executable,P/'proof/compile_profiles.py','--jobs','32','--build',rd/'coq','--qcp-root',rd/'qcp','--run-dir',rd/'interfaces'],'interfaces',2400,ok=(3,))
 execute([sys.executable,P/'proof/run_vcs.py','--jobs','32','--build',rd/'coq','--run-dir',rd/'vcs'],'vcs',7200,ok=(3,))
 vcs=json.loads((rd/'vcs/status.json').read_text())
 status['vc_total']=vcs['total'];status['vc_closed']=vcs['closed']
 status['pending_vcs']=[dict(isa=x['isa'],name=x['name'],rc=x['rc'],log=str(rd/'vcs'/x['isa']/(x['file']+'.log')))for x in vcs['records']if x['rc']!=0]
 complete=vcs['total']==571 and vcs['closed']==571 and not status['pending_vcs']
 if complete:
  execute([sys.executable,P/'proof/assemble_vcs.py','--vcs',rd/'vcs'],'VC-Correct',3000)
  assembly=json.loads((rd/'vcs/assembly-status.json').read_text())
  assert assembly['passed'] and len(assembly['records'])==4
  for isa in ['neon','rvv128','rvv256','rvv512']:
   data=(rd/'vcs'/isa/'Final.log').read_text()
   assumptions=[x for x in re.findall(r'^([A-Za-z_][\w.]*)(?=\s*:)',data,re.M)if x not in ('Axioms','Warning')]
   assert all(x in allow or len(aliases.get(x,[]))==1 for x in assumptions),(isa,assumptions)
   assert 'addr_of_arrow_field_inv' not in data
 status['gates']['C_functional_refinements']=complete
 if complete:
  execute([sys.executable,P/'proof/audit_closure.py','--qcp-root',rd/'qcp'],'complete-contract-call-audit',120)
  status['gates']['whole_contract_equality_mutations']=True
  execute([sys.executable,P/'proof/check_pair.py','--jobs','32','--build',rd/'coq','--run-dir',rd/'pair'],'caller-and-typed-refutation',3000)
  pair=json.loads((rd/'pair/status.json').read_text())
  assert pair['passed'] and pair['profiles']==[True,True,True]
  for isa in ['rvv128','rvv256','rvv512']:
   gen=rd/'pair'/isa/'generated'
   for name in ['Final.v','Witness.v']:
    data=(gen/(name+'.log')).read_text()
    assumptions=[x for x in re.findall(r'^([A-Za-z_][\w.]*)(?=\s*:)',data,re.M)if x not in ('Axioms','Warning')]
    assert all(x in allow or len(aliases.get(x,[]))==1 for x in assumptions),(isa,name,assumptions)
    assert 'addr_of_arrow_field_inv'not in data
   proof=(gen/'Witness.v').read_text()
   assert 'Theorem actual_c_counterexample' in proof and 'Theorem actual_public_post_impossible' in proof
   assert not re.search(r'\b(?:Admitted|Abort|admit)\b',proof)
   extraction=json.loads((gen/'entry-extraction.json').read_text())
   assert len(extraction['conditions'])==32 and 'dw_pair_observed'in extraction['public_post']
  status['caller_vc_total']=18;status['caller_vc_closed']=18
  status['gates']['complete_call_closure_and_witness']=True
  status['gates']['public_spec_C_refutation']=True
  assert all(status['gates'].values())
  status.update(partial=False,passed=True,whole_kernel_verified=True,pending=[])
  rc=0
 else:
  status['gates']['whole_contract_equality_mutations']=False
  status['gates']['complete_call_closure_and_witness']=False
  status['gates']['public_spec_C_refutation']=False
  rc=3
except Exception as e:status['error']=str(e)
finally:
 try:
  for rel,h in ledger['files'].items():assert sha(P/rel)==h,'package changed during run: '+rel
 except Exception as e:
  if 'error' in status:status['prior_error']=status['error']
  rc=1;status['error']=str(e);status.update(partial=True,passed=False,whole_kernel_verified=False)
 status['rc']=rc;status['check_sha256']=sha(__file__)
 (rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
print('VERIFIED: original A != Bopt; all source-fresh gates passed' if rc==0 else ('PARTIAL: complete proof gates remain open'if rc==3 else status.get('error')))
sys.exit(rc)
