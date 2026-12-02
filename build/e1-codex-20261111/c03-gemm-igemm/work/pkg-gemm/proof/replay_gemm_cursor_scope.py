#!/usr/bin/env python3
"""Replay the MSG-43 small-unit proofs and complete native interfaces; always partial."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
P=Path(__file__).resolve().parents[1];sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--regenerate',action='store_true');a=ap.parse_args();assert a.jobs==32
 B=P/'proof/diagnostics/msg43-cursor-units';M=json.loads((B/'manifest.json').read_text());assert all(sha(B/f)==h for f,h in M['files'].items());assert all(sha(P/f)==h for f,h in M['package_dependencies'].items());D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values());env=json.loads((P/'environment.json').read_text());st=dict(rc=1,jobs=32,partial=True,formal_complete=False,positive_kernel_field_credits=0,manifest_sha256=sha(B/'manifest.json'),models_status_sha256=sha(models/'status.json'),commands=[],profiles={},compiled=[],failed=[],raw_generation_replayed=False);start=time.monotonic()
 base=['/usr/bin/prlimit','--as='+str(32*1024**3),'--','/usr/bin/timeout','--kill-after=10','300',env['env_exec'],*env['coq_flags']]
 for g in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(g or'Root')),g]
 for g in ['C03Memory','neon_array']:base+=['-Q',str(models/g),g]
 for n,e in M['helpers'].items():
  q=D/e['source'];q.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(B/e['source'],q)
 for group in sorted({n.rsplit('.',1)[0]for n in M['helpers']}):base+=['-Q',str(D/'helpers'/group),group]
 for v,g in M['profiles'].items():
  r=D/('v'+v);r.mkdir();base+=['-Q',str(r),g['namespace']]
  for f in ['unit_goal.v','Complete.v',*['VC_'+x+'.v'for x in g['fields']]]:shutil.copyfile(B/('v'+v)/f,r/f)
 st['base_argv']=base
 def save():(D/'status.json').write_text(json.dumps(dict(st,seconds=time.monotonic()-start),indent=2)+'\n')
 def command(cmd,p,limit=325):
  t=time.monotonic();rr=subprocess.run(cmd,capture_output=True,text=True,timeout=limit);p.write_text(rr.stdout+rr.stderr);return dict(argv=cmd,rc=rr.returncode,seconds=time.monotonic()-t,log=str(p.relative_to(D)))
 def coq(p):return command(base+[str(p)],p.with_suffix('.log'))
 def phase(paths):
  with cf.ThreadPoolExecutor(max_workers=32)as pool:
   for r in pool.map(coq,paths):
    st['commands'].append(r);st['compiled'if r['rc']==0 else'failed'].append(r['log'])
    if len(st['commands'])%32==0:save()
  assert not st['failed'],st['failed']
 save()
 if a.regenerate:
  def native(v):
   r=D/('v'+v);shutil.copyfile(B/('v'+v)/'unit.c',r/'unit.c');cmd=['/usr/bin/time','-v','/usr/bin/prlimit','--as='+str(64*1024**3),'--','/usr/bin/timeout','--kill-after=10','900',env['env_exec'],'qcp','--arch=64','--endian=little','--no-float-finite-vc','--strategy-application-limit','4096','--input-file='+str(r/'unit.c'),'--coq-output-dir='+str(r/'generated'),'--coq-logic-path='+M['profiles'][v]['namespace'],'-slp',str(P/'proof/strategies'),'C03Memory','-slp',str(P/'vendor/intrinsics-v1.6.6/neon/strategies'),'neon_array'];rec=command(cmd,r/'qcp.log',930);assert rec['rc']==0 and sha(r/'generated/unit_goal.v')==M['profiles'][v]['goal_sha256'];return rec
  with cf.ThreadPoolExecutor(max_workers=32)as pool:st['commands']+=list(pool.map(native,M['profiles']))
  st['raw_generation_replayed']=True;save()
 checked_helpers=set()
 while len(checked_helpers)<len(M['helpers']):
  ready=[n for n,e in M['helpers'].items()if n not in checked_helpers and set(e.get('dependencies',[]))<=checked_helpers];assert ready;phase([D/M['helpers'][n]['source']for n in ready]);checked_helpers.update(ready)
 phase([D/('v'+v)/'unit_goal.v'for v in M['profiles']]);phase([D/('v'+v)/('VC_'+f+'.v')for v,g in M['profiles'].items()for f in g['fields']]);phase([D/('v'+v)/'Complete.v'for v in M['profiles']])
 allow={l.split('#',1)[0].strip()for l in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('')
 def audit(v):
  g=M['profiles'][v];prefix='Require '+g['namespace']+'.Complete.\nSet Printing All.\n';p=D/('Audit'+v+'.v');p.write_text(prefix+''.join('Definition checked_'+f+' : '+g['namespace']+'.unit_goal.'+f+' := '+g['namespace']+'.Complete.VC_Correctness.proof_of_'+f+'.\nPrint Assumptions checked_'+f+'.\n'for f in g['fields']));r=coq(p);log=p.with_suffix('.log').read_text();names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s+:',l))and not l.startswith('Axioms')};aliases={}
  for n in names-allow:
   hits=[x for x in allow if x.endswith('.'+n)]
   if len(hits)==1:aliases[n]=hits[0]
  if aliases:
   q=D/('Names'+v+'.v');q.write_text(prefix+''.join('Check(eq_refl '+n+' : '+n+' = '+x+').\n'for n,x in aliases.items()));rec=coq(q);assert rec['rc']==0;st['commands'].append(rec)
  names={aliases.get(n,n)for n in names};assert not names-allow,(v,names-allow);assert r['rc']==0 and log.count('Axioms:')+log.count('Closed under the global context')==len(g['fields'])and'addr_of_arrow_field_inv'not in log;return v,r,sorted(names)
 with cf.ThreadPoolExecutor(max_workers=32)as pool:
  for v,r,names in pool.map(audit,M['profiles']):st['commands'].append(r);st['profiles'][v]=dict(fields_proved=len(M['profiles'][v]['fields']),full_native_interface=True,exact_type_STANDARD_audit=True,assumptions=names);save()
 st.update(rc=3,attempt_finished=True,all_scoped_fields_checked=True,full_kernel_result=False);save();print({v:g['fields_proved']for v,g in st['profiles'].items()});return 3
if __name__=='__main__':sys.exit(main())
