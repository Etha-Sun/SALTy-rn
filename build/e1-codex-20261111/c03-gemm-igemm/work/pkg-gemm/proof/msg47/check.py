#!/usr/bin/env python3
"""Portable complete GEMM gate; preflight is partial and cannot return rc0."""
from pathlib import Path
import argparse,hashlib,importlib.util,json,os,resource,subprocess,sys,time
P=Path(__file__).resolve().parents[2];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--execute',action='store_true');a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=1,partial=True,passed=False,formal_complete=False,scope='original GEMM at VLEN128/256/512 under C-017b/C-018 and the unchanged canonical spec preconditions; numeric/NaN-class observation',main_result='original kernels are not bitwise equivalent; frozen NaN witnesses remain primary',commands=[],components={},blocked=[]);env=dict(os.environ,PYTHONPYCACHEPREFIX=str(D/'python-cache'))
 def save():
  S['seconds']=time.monotonic()-start;S['children_peak_rss_kib']=resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss;q=D/'status.tmp';q.write_text(json.dumps(S,indent=2)+'\n');q.replace(D/'status.json')
 def run(label,script,args=(),expected=3,limit=7200):
  cmd=[sys.executable,str(P/script),'--jobs',str(a.jobs),'--run-dir',str(D/label),*map(str,args)];t=time.monotonic()
  with(D/(label+'.log')).open('w')as f:
   try:r=subprocess.run(['/usr/bin/timeout','--kill-after=30',str(limit),*cmd],stdout=f,stderr=subprocess.STDOUT,env=env,timeout=limit+45);rc=r.returncode
   except subprocess.TimeoutExpired:rc=124
  S['commands'].append(dict(argv=cmd,rc=rc,expected_rc=expected,seconds=time.monotonic()-t,outer_timeout_seconds=limit));S['components'][label]=rc==expected;save();assert rc==expected,(label,rc)
  return json.load(open(D/label/'status.json'))
 save()
 try:
  ledger=P/'proof/msg47/package-ledger.json';L=json.load(open(ledger));S['ledger_sha256']=sha(ledger);assert all(sha(P/f)==h for f,h in L['package_files'].items());assert all(sha(Path(f))==h for f,h in L['used_external_tools'].items());S['package_and_tool_pins_checked']=True
  N=json.load(open(P/'proof/reuse-rvv-gemm/msg46-native/manifest.json'));A=json.load(open(P/'proof/reuse-neon/manifest.json'));C=json.load(open(P/'proof/msg47/public/manifest.json'));assert all(N['fresh_counts'][v]['proved']==N['fresh_counts'][v]['total']==2515 and not N['pending'][v]and N['native_interfaces'][v]['checked']for v in ['128','256','512']);assert N['inherited_field_credits']==0 and A['body_closed']and len(A['current_fields'])==883 and not A['current_pending'];assert sum(map(len,C['fields'].values()))==161 and all(not x for x in C['pending'].values());S['native_source_inventory_checked']=True
  mod=importlib.util.spec_from_file_location('gemm47_identity',P/'proof/msg47/public/identity.py');m=importlib.util.module_from_spec(mod);mod.loader.exec_module(m);S['contract_identity_and_mutation_checks']=m.check();assert len(S['contract_identity_and_mutation_checks'])==28
  b=run('b1','proof/msg47/b1.py',limit=300);assert b['b1_checked'];S['b1_checked']=True
  p=run('lowering','proof/msg47/lowering.py',expected=0,limit=900);assert p['all_units_identical']and p['A_unit_sha256']==A['current_generation']['unit_sha256']
  if not a.execute:
   S.update(rc=3,blocked=['preflight only; complete cold proof, independent audits, public regeneration and runtime replay require --execute']);save();return 3
  model=run('models','proof/msg47/models.py',limit=1800);assert model['models_passed']and not model['failed']
  ar=run('A','proof/msg47/replay_a.py',['--models-dir',D/'models'],limit=14400);assert ar['native_interface_complete']and len(ar['audited'])==883 and not ar['failed']and not ar['audit_failures'];S['A_body_verified']=True
  S['B_counts']={}
  for v in ['128','256','512']:
   br=run('B'+v,'proof/msg47/replay.py',['--vlen',v,'--models-dir',D/'models'],limit=14400);assert br['native_interface_complete']and br['source_transport_checked']and len(br['audited'])==2515 and not br['failed']and not br['audit_failures'];S['B_counts'][v]=dict(proved=2515,total=2515);save()
  pn=run('public-native','proof/msg47/public/native.py',limit=900);assert pn['all_native_goals_identical']and len(pn['matched'])==10
  pc=run('public','proof/msg47/public/replay.py',['--models-dir',D/'models'],limit=7200);assert pc['public_chain_passed']and pc['all_native_interfaces_checked']and pc['standard_allowlist_checked']and len(pc['audited'])==161 and len(pc['interfaces'])==10
  ce=run('nan-witnesses','proof/msg47/nan_replay.py',expected=0,limit=1800);assert ce['original_counterexamples_reproduced']and len(ce['results'])==8
  hr=run('helpers','proof/msg47/runtime.py',['--mode','helpers'],expected=0,limit=1800);assert hr['all_profile_runtime_tokens_identical'];hs=json.load(open(D/'helpers/native/status.json'));assert hs['passed']and hs['rc']==0;assert all(all(f in r['argv']for f in L['compiler_premises'])for r in hs['commands']if'-target'in r['argv'])
  pr=run('product','proof/msg47/product_runtime.py',['--native-dir',D/'helpers/native'],expected=0,limit=600);assert pr['all_call_arguments_and_proxy_counts_checked']and len(pr['runs'])==18
  cp=run('copy','proof/msg47/copy.py',['--a-lowering',D/'lowering/original','--b-lowering',D/'lowering/r58'],expected=0,limit=1800);assert cp['rc']==0 and all(e['include_and_calls_checked']for e in cp['headers'].values())
  assert sha(ledger)==S['ledger_sha256']and all(sha(P/f)==h for f,h in L['package_files'].items());S.update(rc=0,partial=False,passed=True,formal_complete=True,caller_closed=True,comparator_closed=True,public_post_connected=True,original_counterexamples_reproduced=True,helper_bodies_executed=True,total_private_kernel_fields=8398,total_public_and_comparator_fields=161,conditions=['VEKTO-C-017b','VEKTO-C-018'],observation='unchanged canonical spec: numeric/NaN class; signed zeros identified');save();return 0
 except BaseException as e:S['error']=repr(e);save();raise
if __name__=='__main__':raise SystemExit(main())
