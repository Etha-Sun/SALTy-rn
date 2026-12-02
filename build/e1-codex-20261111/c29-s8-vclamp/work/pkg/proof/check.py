#!/usr/bin/env python3
"""Fresh c29 replay. Development stages always return 3; incomplete proofs never pass."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib,json,os,re,resource,shutil,subprocess,sys,time,threading
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/"proof"))
import gates
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True,type=Path);ap.add_argument('--repo',type=Path);ap.add_argument('--stage',choices=['goals','proofs']);ap.add_argument('--unit',choices=['neon','rvv128','rvv256','rvv512','spec128','spec256','spec512']);a=ap.parse_args()
 repo=a.repo.resolve() if a.repo else next((p for p in PKG.parents if (p/'.local/qcp/env-exec.sh').is_file()),None)
 if repo is None:raise RuntimeError('Provide --repo for the pinned external environment')
 if a.unit and not a.stage:raise RuntimeError('--unit requires a development --stage')
 if not a.stage and a.jobs!=32:raise RuntimeError('The full gate requires --jobs 32')
 rd=a.run_dir.resolve();rd.mkdir(parents=True,exist_ok=True)
 if any(rd.iterdir()):raise RuntimeError('Run directory must be empty')
 lib=repo/'build/e2e3-workers-20261106/intrinsics-v1.7.4';env=repo/'.local/qcp/env-exec.sh'
 flags=json.loads((repo/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 st=dict(host_memory_info=Path('/proc/meminfo').read_text(),command_line=[sys.executable,*sys.argv],passed=False,partial=True,whole_kernel_verified=False,jobs=a.jobs,commands=[],gates={});lock=threading.Lock();start=time.monotonic()
 def save():
  st['seconds']=time.monotonic()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def run(name,cmd,seconds=600,mem=32,required=True):
  cmd=['timeout',str(seconds),'prlimit',f'--as={mem*2**30}','--',*map(str,cmd)];t=time.monotonic();log=rd/(name+'.log');log.parent.mkdir(parents=True,exist_ok=True)
  with log.open('w') as f:p=subprocess.run(cmd,stdout=f,stderr=subprocess.STDOUT,cwd=rd,env=dict(os.environ,RVV_PTR_LOWER_REPO=str(repo),ZIG_GLOBAL_CACHE_DIR=str(rd/'zig-global'),ZIG_LOCAL_CACHE_DIR=str(rd/'zig-local')))
  with lock:
   st['commands'].append(dict(label=name,argv=cmd,rc=p.returncode,seconds=time.monotonic()-t,memory_gib=mem,timeout_seconds=seconds,children_maxrss_kib=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss));save()
  if required and p.returncode:raise RuntimeError(f'{name}: rc={p.returncode}; see {log}')
  return p.returncode
 coq=rd/'coq';rv=coq/'VektoRvv';nl=coq/'NeonLib';own=coq/'C29';strat=coq/'C29Strategies'
 base=['-Q',rv,'VektoRvv','-Q',nl,'NeonLib','-Q',own,'C29','-Q',strat,'C29Strategies']
 def cc(name,p,extra=(),required=True,seconds=600):return run(name,[env,*flags,*base,*extra,p],required=required,seconds=seconds)
 def one_goal(v):
  name='neon' if v==0 else f'rvv{v}';d=rd/name
  gen='neon_unit.py' if v==0 else 'rvv_unit.py';lower=rd/'lower-neon/unit.normalized.c' if v==0 else rd/'lower-rvv/s8-vclamp.Bopt-rvv.lowered.c'
  run('gen-'+name,['python3',PKG/'proof/gen'/gen,'--lib',lib,'--lowered',lower,'--out',d,*([] if v==0 else ['--vlen',v])])
  ns='C29Neon' if v==0 else f'C29Rvv{v}';layout='C29NeonLayout' if v==0 else f'C29Layout{v}'
  extra=['-Q',d/'layout',layout,'-Q',d/'qcp',ns]
  cc('layout-'+name,d/'layout/Layout.v',extra)
  run('cpp-'+name,['gcc','-E','-P','-CC','-nostdinc',d/'kernel.c','-o',d/'flat.c'])
  run('qcp-'+name,[env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'flat.c'),'--coq-output-dir='+str(d/'qcp'),'--coq-logic-path='+ns,'-slp',PKG/'proof/strategies','C29Strategies'],mem=64)
  cc('goal-'+name,d/'qcp/flat_goal.v',extra)
  return (name,d,ns,extra)
 def one_spec(v):
  name=f'spec{v}';d=rd/name;ns=f'C29Spec{v}'
  run('gen-'+name,['python3',PKG/'proof/gen/spec_unit.py','--vlen',v,'--neon',rd/'neon/kernel.c','--rvv',rd/f'rvv{v}/kernel.c','--out',d])
  extra=['-Q',d/'qcp',ns]
  run('cpp-'+name,['gcc','-E','-P','-CC','-nostdinc',d/'kernel.c','-o',d/'flat.c'])
  run('qcp-'+name,[env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'flat.c'),'--coq-output-dir='+str(d/'qcp'),'--coq-logic-path='+ns,'-slp',PKG/'proof/strategies','C29Strategies'],mem=64)
  cc('goal-'+name,d/'qcp/flat_goal.v',extra)
  return (name,d,ns,extra)
 def prove(unit):
  name,d,ns,extra=unit;goal=(d/'qcp/flat_goal.v').read_text();auto=(d/'qcp/flat_proof_auto.v').read_text();preamble=auto[:auto.index('Lemma ')]
  names=re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M);out=d/'proofs';out.mkdir();proof_ns='C29Proof_'+name;proof_extra=[*extra,'-Q',out,proof_ns]
  def one(item):
   i,n=item;p=out/f'VC{i:03}.v';setup=f'unfold {n}; '
   if f'Definition {n}_aux' in goal:setup+=f'intro Hpure; clear Hpure; unfold {n}_aux; '
   # Disjunctions are alternative proof obligations; choose the full pre-state.
   definition=goal[goal.index('Definition '+n+' :='):];definition=definition.split('\nDefinition ',1)[0]
   if '\n) \\/\n(' in definition:setup+='left; '
   body=('Proof. '+setup+'pre_process; try unfold UndefStructPredxnn_s8_minmax_params; try unfold UndefStructPredvint8m8_t; try unfold '
    'UndefStructPredint8x16_t; try unfold UndefStructPredint8x8_t; try unfold UndefStructPreduint16x4_t; try unfold UndefStructPreduint32x2_t; '
    'cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *; rewrite ?c29_local_field in *; repeat rewrite signed_last_nbits_eq in * by (cbn; lia); c29_abs_arrays; entailer!; '
    'rewrite ?Z.sub_diag, ?Z.sub_0_r, ?Z.mul_1_r, ?Z.quot_1_r, ?Z.rem_1_r in *; '
    'repeat rewrite unsigned_last_nbits_eq in * by (cbn; lia); try lia; try apply UCharArray.full_to_undef_full; try apply UShortArray.full_to_undef_full; try apply UIntArray.full_to_undef_full; try apply CharArray.full_to_undef_full; try (apply c29_char_undef_address;lia); try c29_small_bits; c29_empty_char; try (entailer!; lia); try (apply c29_char_undef_address;lia). Qed.\n')
   manual=PKG/'proof/manual'/('rvv-initial.v.inc' if n=='test_rvv_entail_wit_1' else n+'.v.inc')
   if manual.is_file():body=manual.read_text().replace('@N@',name.removeprefix('rvv'))
   p.write_text(preamble+'From C29 Require Import ClampMemory Automation AddressFacts NeonFacts NeonMemory.\n'+f'Lemma proof_of_{n} : {n}.\n'+body)
   rc=cc(name+'/proofs/'+p.stem,p,proof_extra,required=False,seconds=180)
   return dict(name=n,module=p.stem,rc=rc)
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:res=list(pool.map(one,enumerate(names)))
  status=dict(total=len(res),proved=sum(x['rc']==0 for x in res),results=res,passed=False,partial=True)
  (out/'status.json').write_text(json.dumps(status,indent=2)+'\n');print(name,status['proved'],'/',status['total'],flush=True)
  if status['proved']==status['total'] and len(names)==len(re.findall(r'^Axiom proof_of_(\w+)\s*:',goal,re.M)):
   final_ns='C29Checked_'+name
   final_dir=rd/'checked'/name;final_dir.mkdir(parents=True)
   target=final_dir/'Final.v'
   strategy='c29_compare_array_strategy_proof' if name.startswith('spec') else 'c29_array_strategy_proof'
   text='From '+ns+' Require Import flat_goal.\nFrom '+proof_ns+' Require Import '+ ' '.join(r['module'] for r in res)+'.\n'
   text+='From C29Strategies Require Import '+strategy+'.\nModule Checked : VC_Correct.\nInclude '+strategy+'.\n'
   text+='\n'.join('Include '+r['module']+'.' for r in res)+'\nEnd Checked.\n'
   target.write_text(text)
   cc('final-'+name,target,[*proof_extra,'-Q',final_dir,final_ns])
   status['body_complete']=True;status['checked_namespace']=final_ns;status['passed']=True;status['partial']=False
  (out/'status.json').write_text(json.dumps(status,indent=2)+'\n')
  return status
 try:
  ledger=json.loads((PKG/'ledger.json').read_text())
  gates.identity(PKG,repo,lib,ledger)
  st['ledger_sha256']=sha(PKG/'ledger.json')
  st['gates']['identity']=True
  for d in [rv,nl,own,strat]:d.mkdir(parents=True)
  shutil.copyfile(lib/'rvv/RvvModel.v',rv/'RvvModel.v');shutil.copyfile(lib/'neon/NeonLib.v',nl/'NeonLib.v');shutil.copyfile(lib/'neon/NeonLibFacts.v',nl/'NeonLibFacts.v')
  for f in ['ClampSpec.v','ClampMemory.v','Automation.v','NeonFacts.v','AddressFacts.v','NeonMemory.v','Witness.v']:shutil.copyfile(PKG/'proof/coq'/f,own/f)
  with ThreadPoolExecutor(max_workers=2) as pool:list(pool.map(lambda x:cc('lib-'+x.stem,x),[rv/'RvvModel.v',nl/'NeonLib.v']))
  cc('lib-NeonLibFacts',nl/'NeonLibFacts.v')
  for f in ['ClampSpec.v','ClampMemory.v','Automation.v','NeonFacts.v','AddressFacts.v','NeonMemory.v','Witness.v']:cc('coq-'+f,own/f)
  run('strategy-generate',[env,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(PKG/'proof/strategies/c29_array.strategies'),'--coq-output-dir='+str(strat),'--coq-logic-path=C29Strategies'])
  shutil.copyfile(PKG/'proof/coq/c29_array_strategy_proof.v',strat/'c29_array_strategy_proof.v')
  for f in ['c29_array_strategy_goal.v','c29_array_strategy_proof.v']:cc(f,strat/f)
  run('compare-strategy-generate',[env,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(PKG/'proof/strategies/c29_compare_array.strategies'),'--coq-output-dir='+str(strat),'--coq-logic-path=C29Strategies'])
  shutil.copyfile(PKG/'proof/coq/c29_compare_array_strategy_proof.v',strat/'c29_compare_array_strategy_proof.v')
  for f in ['c29_compare_array_strategy_goal.v','c29_compare_array_strategy_proof.v']:cc(f,strat/f)
  tool=PKG/'tools-vendor/rvv_ptr_lower/rvv_ptr_lower.py'
  pre=rd/'pre';pre.mkdir()
  run('neon-pre',['gcc','-E','-P','-CC','-nostdinc',PKG/'contracts/neon_unit.c','-o',pre/'unit.i'])
  run('lower-neon',['python3',tool,pre/'unit.i','--isa','neon','--preprocessed','--config',tool.parent/'config-neon-xc.json','--entry','test_neon','--out-dir',rd/'lower-neon'])
  run('lower-rvv',['python3',tool,PKG/'impl/s8-vclamp.Bopt-rvv.c','--isa','rvv','--entry','test_rvv','--out-dir',rd/'lower-rvv'])
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:units=list(pool.map(one_goal,[0,128,256,512]))
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:units+=list(pool.map(one_spec,[128,256,512]))
  st['gates']['all_bodies_symbolic_execution_and_goal_typing']=True
  st['contracts_and_closure']=gates.contracts_and_closure(PKG,lib,rd)
  st['gates']['contracts_equal_mutations_rejected_and_calls_closed']=True
  run('b1-scan',['python3',PKG/'tools/scan_goal.py',*[u[1]/'qcp/flat_goal.v' for u in units]])
  scan=(rd/'b1-scan.log').read_text();m=re.search(r'TOTAL: (\d+) VCs, (\d+) LHS atoms examined, (\d+) VCs with duplicate-address LHS in (\d+) files',scan)
  assert m and int(m[1])>0 and int(m[2])>0 and int(m[3])==0 and int(m[4])==7
  st['b1_summary']=[int(m[i]) for i in range(1,5)]
  st['gates']['b1_scan']=True
  if a.stage=='goals':st['exit_code']=3;return 3
  if a.unit:units=[u for u in units if u[0]==a.unit]
  st['vc_status']={}
  for unit in units:st['vc_status'][unit[0]]=prove(unit)
  st['gates']['all_body_obligations']=all(x['proved']==x['total'] and x.get('body_complete') for x in st['vc_status'].values())
  if a.stage:st['exit_code']=3;return 3
  assert st['gates']['all_body_obligations'],'Unproved body obligations'
  assert len(units)==7
  all_extra=[];audit_names=[]
  for name,d,ns,extra in units:
   all_extra += [*extra,'-Q',d/'proofs','C29Proof_'+name,'-Q',rd/'checked'/name,'C29Checked_'+name]
   audit_names += ['C29Checked_'+name+'.Final.Checked.proof_of_'+r['name'] for r in st['vc_status'][name]['results']]
  for strategy in ['c29_array','c29_compare_array']:
   text=(strat/(strategy+'_strategy_goal.v')).read_text()
   names=re.findall(r'^\s*Axiom (\w+)_correctness',text,re.M)
   assert names
   audit_names += ['C29Strategies.'+strategy+'_strategy_proof.'+n+'_correctness' for n in names]
  audit_names += ['C29.AddressFacts.c29_local_field','C29.Witness.c29_minvl_ok']
  audit=rd/'Audit.v';audit.write_text('Require '+ ' '.join('C29Checked_'+u[0]+'.Final' for u in units)+'.\n'+
    ''.join('Print Assumptions '+n+'.\n' for n in audit_names))
  cc('assumptions-audit',audit,all_extra,seconds=1800)
  st['assumptions']=gates.audit_assumptions((rd/'assumptions-audit.log').read_text(),repo/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt',len(audit_names))
  st['gates']['all_fields_assumptions_allowlisted']=True
  assert all(any(r['name'].startswith('c29_witness_') for r in st['vc_status'][f'spec{v}']['results']) for v in (128,256,512))
  st['gates']['concrete_c_witness_all_vlen']=True
  run('original-and-lowered-difftest',['python3',PKG/'difftest/run.py','--repo',repo,'--run-dir',rd/'difftest-kernel','--lowered-neon',rd/'lower-neon/unit.normalized.c','--lowered-rvv',rd/'lower-rvv/s8-vclamp.Bopt-rvv.lowered.c'],seconds=1800)
  dt=json.loads((rd/'difftest-kernel/difftest-status.json').read_text());assert dt['passed'] and dt['lowered_bodies_match_originals'] and dt['comparison_body_checked']
  st['kernel_difftest']=dt['profiles'];st['gates']['fresh_original_lowered_and_comparator_difftest']=True
  run('intrinsic-difftest',['python3',PKG/'difftest/intrinsics.py','--repo',repo,'--run-dir',rd/'difftest-intrinsics','--models',coq,'--lowered-rvv',rd/'lower-rvv','--jobs',a.jobs],seconds=1800)
  dt=json.loads((rd/'difftest-intrinsics/status.json').read_text());assert dt['passed'] and len(dt['groups'])==34
  st['intrinsic_cases']=dt['groups'];st['gates']['fresh_intrinsics_and_negative_controls']=True
  gates.identity(PKG,repo,lib,ledger);assert sha(PKG/'ledger.json')==st['ledger_sha256']
  st['gates']['end_identity']=True
  assert all(st['gates'].values())
  st['passed']=True;st['partial']=False;st['whole_kernel_verified']=True;st['exit_code']=0
  return 0
 except Exception as e:
  st['error']=str(e);st['exit_code']=1;print(str(e),file=sys.stderr);return 1
 finally:save()
if __name__=='__main__':sys.exit(main())
