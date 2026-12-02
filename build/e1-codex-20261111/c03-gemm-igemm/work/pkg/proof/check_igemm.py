#!/usr/bin/env python3
"""Standalone original IGEMM gate; preflight is partial, kernel regeneration is an optional supervisor-long action."""
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,sys,time,importlib.util,threading
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--execute',action='store_true');ap.add_argument('--supervisor-long',action='store_true');ap.add_argument('--regenerate-kernels',action='store_true');a=ap.parse_args();assert a.jobs==32 and(not a.regenerate_kernels or(a.execute and a.supervisor_long));D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);st=dict(rc=1,partial=True,formal_complete=False,passed=False,jobs=32,argv=[sys.executable,*sys.argv],scope='original NEON/Bopt IGEMM only at VLEN 128/256/512 under C-017b and C-018',commands=[],components={},blocked=[]);start=time.monotonic();save_lock=threading.RLock()
 def save():
  with save_lock:st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 save()
 def run(name,script,extra=(),expected=3,limit=7200):
  cmd=[sys.executable,str(P/script),'--jobs','32','--run-dir',str(D/name),*map(str,extra)];t=time.monotonic()
  with(D/(name+'.log')).open('w')as log:
   try:r=subprocess.run(['/usr/bin/timeout','--kill-after=10',str(limit),*cmd],stdout=log,stderr=subprocess.STDOUT,timeout=limit+30);rc=r.returncode
   except subprocess.TimeoutExpired:rc=124
  rec=dict(argv=cmd,rc=rc,expected_rc=expected,outer_timeout_seconds=limit,seconds=time.monotonic()-t);
  with save_lock:st['commands'].append(rec);st['components'][name]=rc==expected;save()
  assert rc==expected,(name,rc);return json.loads((D/name/'status.json').read_text())if(D/name/'status.json').exists()else{}
 try:
  L=json.loads((P/'ledger.json').read_text());st['ledger_sha256']=sha(P/'ledger.json');assert all(sha(P/f)==h for f,h in L['package_files'].items());assert all(sha(Path(f))==h for f,h in L['external_tools'].items());assert all(sha(P/f)==h for p in ['igemm_r58_lowering','gemm_r58_lowering']for f,h in L[p]['files'].items());st['pins_checked']=True
  B=P/'proof/reuse-igemm';AM=json.loads((B/'manifest.json').read_text());BM=json.loads((P/'proof/reuse-rvv-igemm/r58-33/manifest.json').read_text());CM=json.loads((P/'proof/igemm-pair/manifest.json').read_text());sys.path.insert(0,str(P/'proof/igemm-pair'));from identity import check,inventory
  st['contract_identities']=check();assert len(st['contract_identities'])==24
  for label,u in CM['units'].items():
   raw=(P/'proof/igemm-pair'/u['raw_goal']).read_text();assert set(re.findall(r'^Axiom proof_of_(\w+) :',raw,re.M))==set(u['fields'])==set(u['proofs']);assert u['complete_module']in CM['modules']
  st['body_inventory']={label:inventory((P/'proof/igemm-pair'/u['source']).read_text(),(P/'proof/igemm-pair'/u['raw_goal']).read_text())for label,u in CM['units'].items()}
  st['body_inventory']['A']=inventory((B/AM['current_generation']['unit_source']).read_text(),(B/AM['current_generation']['goal_source']).read_text())
  for v,g in BM['generations'].items():st['body_inventory']['B'+v]=inventory((P/'proof/reuse-rvv-igemm/r58-33'/g['unit_source']).read_text(),(P/'proof/reuse-rvv-igemm/r58-33'/g['goal_source']).read_text())
  st['public_inventory_checked']=True
  run('lowering','proof/prepare_original.py',expected=0,limit=600);run('r58-lowering','proof/prepare_igemm_r58_original.py',expected=0,limit=300)
  aa=['--lowering-dir',D/'lowering','--memory-gib','64'];bb=['--lowering-dir',D/'r58-lowering','--memory-gib','64','--do-while-normalise']
  run('a-unit','proof/prepare_igemm_neon_pair.py',aa,limit=600)
  for v in [128,256,512]:run('b'+str(v)+'-unit','proof/prepare_igemm_rvv_units.py',bb+['--vlen',v],limit=600)
  assert sha(D/'a-unit/unit.c')==AM['current_generation']['unit_sha256']
  for v,g in BM['generations'].items():assert sha(D/('b'+v+'-unit/unit.c'))==g['unit_sha256']
  assert sha(B/AM['current_generation']['goal_source'])==AM['current_generation']['goal_sha256']
  for v,g in BM['generations'].items():assert sha(P/'proof/reuse-rvv-igemm/r58-33'/g['goal_source'])==g['goal_sha256']
  st['native_generation_binding']=dict(policy='reuse completed accepted raw generations only after fresh strict lowering and identical prepared unit hashes; independently recompile every actual VC and complete interface',A=AM['current_generation'],B=BM['generations'])
  if not a.execute:
   st.update(rc=3,blocked=['preflight only; execute the complete cold proof, audit and runtime replay']);save();return 3
  assert AM.get('formal_complete')and not AM['current_pending']and len(AM['current_fields'])==AM['current_generation']['fields']and AM.get('vc_interface'), 'A complete actual body bundle is required'
  if a.regenerate_kernels:
   # Optional native B regeneration previously exceeded two hours per profile.
   native=[('a-native','proof/prepare_igemm_neon_pair.py',aa+['--execute','--seconds','7000'],3,7050)]+[('b'+str(v)+'-native','proof/prepare_igemm_rvv_units.py',bb+['--vlen',v,'--execute','--supervisor-long','--seconds','43200'],3,43300)for v in [128,256,512]]
   with cf.ThreadPoolExecutor(max_workers=4)as pool:list(pool.map(lambda x:run(*x),native))
   assert (D/'a-native/goal/unit_goal.v').read_bytes()==(B/AM['current_generation']['goal_source']).read_bytes()
   for v,g in BM['generations'].items():assert(D/('b'+v+'-native/goal/unit_goal.v')).read_bytes()==(P/'proof/reuse-rvv-igemm/r58-33'/g['goal_source']).read_bytes()
   st['native_kernel_goals_regenerated_identically']=True
  run('models','proof/models.py',limit=7200)
  ar=run('a-replay','proof/replay_neon_support.py',['--bundle','igemm','--models-dir',D/'models','--execute'],limit=7200);assert ar['replay_passed']and AM['vc_interface'].rsplit('.',1)[0]in ar['compiled'];au=run('a-audit','proof/audit_igemm.py',['--bundle','igemm','--replay-dir',D/'a-replay'],limit=1800);assert au['assumptions_passed']and au['current_fields']==AM['current_generation']['fields'];st['A_body_verified']=True
  br=run('b-legacy','proof/replay_rvv_igemm.py',['--generation','corrected02','--models-dir',D/'models','--execute'],limit=7200);assert not br['failed'];br=run('b-r58','proof/replay_r58_igemm.py',['--models-dir',D/'models','--legacy-replay-dir',D/'b-legacy'],limit=7200);assert br['assumptions_passed']and br['all_native_vc_interfaces_compiled']and all(x['proved']==x['total']==949 and not x['pending']for x in br['counts'].values());st['Bopt_body_verified']=True
  nr=run('public-native','proof/igemm-pair/native.py',limit=600);assert nr['all_native_goals_identical'];cr=run('public-replay','proof/igemm-pair/replay.py',['--a-replay-dir',D/'a-replay'],limit=7200);assert cr['public_chain_passed']and not cr['pending']and len(cr['audited'])==11
  run('original','difftest/igemm_original.py',expected=0,limit=1800);hr=run('helpers','difftest/igemm_helpers.py',expected=0,limit=1800);run('product-runtime','difftest/igemm_pair_replay.py',['--native-dir',D/'helpers/native'],expected=0,limit=600)
  cp=run('copy','difftest/igemm_copy.py',['--a-lowering',D/'lowering','--b-lowering',D/'r58-lowering'],expected=0,limit=1800);assert cp['rc']==0 and all(h['include_and_calls_checked']for h in cp['headers'].values())
  for folder in ['original/native','helpers/native']:
   r=json.loads((D/folder/'status.json').read_text());assert r['rc']==0 and r['passed'];builds=[x['argv']for x in r['commands']if'-target'in x['argv']];assert builds and all(all(p in cmd for p in L['compiler_premises'])for cmd in builds)
  assert sha(P/'ledger.json')==st['ledger_sha256']and all(sha(P/f)==h for f,h in L['package_files'].items());st.update(rc=0,partial=False,formal_complete=True,passed=True,caller_closed=True,comparator_closed=True,public_post_connected=True,original_counterexamples_reproduced=True,helper_bodies_executed=True,conditions=['VEKTO-C-017b','VEKTO-C-018']);save();return 0
 except Exception as ex:st['error']=repr(ex);save();raise
if __name__=='__main__':raise SystemExit(main())
