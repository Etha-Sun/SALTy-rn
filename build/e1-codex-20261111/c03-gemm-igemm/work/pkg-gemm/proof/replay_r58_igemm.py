#!/usr/bin/env python3
"""Replay freshly retyped R58 IGEMM fields and audit exact types independently."""
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--legacy-replay-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--prepare-goals-only',action='store_true');ap.add_argument('--goals-dir',type=Path);a=ap.parse_args();assert a.jobs==32 and not(a.prepare_goals_only and a.goals_dir)
 ledger=json.loads((P/'ledger.json').read_text());assert all(sha(Path(f))==h for f,h in ledger['external_tools'].items());assert all(sha(P/f)==h for f,h in ledger['package_files'].items()if f.startswith('proof/reuse-rvv-igemm/r58-33/')or f=='proof/replay_r58_igemm.py')
 B=P/'proof/reuse-rvv-igemm/r58-33';M=json.loads((B/'manifest.json').read_text());legacy=a.legacy_replay_dir.resolve();S=json.loads((legacy/'status.json').read_text());LM=json.loads((P/'proof/reuse-rvv-igemm/corrected02/manifest.json').read_text());assert set(S['compiled'])==set(LM['modules'])and not S['failed'];assert S['generation']=='corrected02'
 for e in LM['modules'].values():assert sha(legacy/e['source'])==e['sha256']==sha(P/'proof/reuse-rvv-igemm/corrected02'/e['source'])
 models=a.models_dir.resolve();ms=json.loads((models/'status.json').read_text());assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values())
 env=json.loads((P/'environment.json').read_text());base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','240',env['env_exec'],*env['coq_flags']]
 for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(group or'Root')),group]
 for group in ['C03Memory','neon_array']:base+=['-Q',str(models/group),group]
 for group in sorted({Path(e['source']).parts[1]for e in LM['modules'].values()}):base+=['-Q',str(legacy/'coq'/group),''if group=='Root'else group]
 for audit in M['audits']:
  assert sha(B/audit['source'])==audit['sha256'];assert all(sha(B/f)==h for f,h in audit.get('logs',{}).items())
 D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=1,partial=True,formal_complete=False,commands=[],compiled=[],failed=[],audited=[],counts={},manifest_sha256=sha(B/'manifest.json'),legacy_state_sha256=sha(legacy/'status.json'));start=time.monotonic();modules=M['modules']
 for v,g in M['generations'].items():
  assert sha(B/g['unit_source'])==g['unit_sha256']and sha(B/g['goal_source'])==g['goal_sha256'];raw=(B/g['goal_source']).read_text();assert set(re.findall(r'^Axiom proof_of_(test_rvv_\w+) :',raw,re.M))==set(g['fields']);adapted=B/modules[g['adapted_goal_module']]['source'];ns=g['adapted_goal_module'].rsplit('.',1)[0];assert adapted.read_text().replace('From '+ns+' Require Import Layouts.\n','',1)==raw
 for name,e in modules.items():
  f=B/e['source'];assert sha(f)==e['sha256'];assert not re.search(r'\bAdmitted\.|\bAbort\.|\btimeout\s+\d+|addr_of_arrow_field_inv',f.read_text());dest=D/e['source'];dest.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(f,dest)
 for group in sorted({Path(e['source']).parts[1]for e in modules.values()}):base+=['-Q',str(D/'coq'/group),group]
 st['base_argv']=base
 # Every legacy actual-field import is restricted to a byte-identical definition closure.
 sys.path.insert(0,str(P/'proof'));from reuse_actual_neon import definitions
 def blocks(text):return {m[1]:m[0]for m in re.finditer(r'^Definition (\w+) :=.*?(?=^Definition |^Module Type|\Z)',text,re.M|re.S)}
 def identical(f,new,old,seen=None):
  seen=set()if seen is None else seen
  if f in seen:return True
  seen.add(f)
  if f not in new or f not in old or new[f]!=old[f]:return False
  return all(identical(n,new,old,seen)for n in (set(re.findall(r'\b\w+\b',new[f]))&new.keys())-{f})
 oldmods={c.rsplit('.',1)[0]for c in LM['fields'].values()}
 for v,g in M['generations'].items():
  new=blocks((B/g['goal_source']).read_text());old=blocks((P/'proof/reuse-rvv-igemm/corrected02'/LM['generations'][v]['goal_source']).read_text())
  exact={f for f in g['fields']if v+'/'+f in LM['fields']and identical(f,new,old)}
  assert exact==set(M['exact_reuse'][v])and len(exact)==151
  for k,c in M['fields'].items():
   if not k.startswith(v+'/'):continue
   text=(B/modules[c.rsplit('.',1)[0]]['source']).read_text();imports=oldmods&set(re.findall(r'\b[A-Za-z_]\w*(?:\.\w+)+\b',text))
   if imports:assert k.split('/')[1]in exact and imports=={LM['fields'][k].rsplit('.',1)[0]}
   else:assert not re.search(r'\b[\w.]+\.VC_test_rvv_',text)
 def save():st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 def run(file,limit=1200):
  cmd=base[:];cmd[cmd.index('/usr/bin/timeout')+2]=str(limit);cmd+=[str(file)];t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit+25);rc,log=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,log=124,((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
  file.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,source=str(file.relative_to(D)),sha256=sha(file)),log
 goalnames={g['adapted_goal_module']for g in M['generations'].values()}|{g['adapted_goal_module'].rsplit('.',1)[0]+'.Layouts'for g in M['generations'].values()};done=set()
 if a.goals_dir:
  cache=a.goals_dir.resolve();cs=json.loads((cache/'status.json').read_text());assert cs['rc']==3 and cs['goals_prepared']and not cs['failed']and set(cs['compiled'])==goalnames
  assert cs['models_state_sha256']==sha(models/'status.json')and cs['legacy_state_sha256']==sha(legacy/'status.json')
  records={c['source']:c for c in cs['commands']if c['rc']==0}
  for v,g in M['generations'].items():
   cg=cs['generations'][v];assert(g['unit_sha256'],g['goal_sha256'],g['fields'])==(cg['unit_sha256'],cg['goal_sha256'],cg['fields'])
  for name in goalnames:
   e=modules[name];ce=cs['prepared_modules'][name];assert e['sha256']==ce['sha256']==sha(cache/ce['source'])==records[ce['source']]['sha256'];assert(cache/ce['source']).with_suffix('.vo').exists();shutil.copyfile((cache/ce['source']).with_suffix('.vo'),(D/e['source']).with_suffix('.vo'));done.add(name)
  st.update(reused_compiled_goal_definitions=sorted(done),goal_cache_state_sha256=sha(cache/'status.json'),goal_cache_scope='identical raw goal, unit, Layouts, goal module source and model/dependency state; no field proof or validity status reused')
 left=(goalnames if a.prepare_goals_only else set(modules))-done;failed=set();st.update(compiled=sorted(done),pending=sorted(left));save()
 with cf.ThreadPoolExecutor(max_workers=32)as pool:
  while left:
   blocked={m for m in left if set(modules[m]['dependencies'])&failed};left-=blocked;failed|=blocked;ready=sorted(m for m in left if set(modules[m]['dependencies'])<=done)
   if not ready:break
   for name,(r,_)in zip(ready,pool.map(lambda m:run(D/modules[m]['source'],1200),ready)):
    st['commands'].append(r);(done if r['rc']==0 else failed).add(name);left.remove(name)
   st.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left));save()
 if failed or left:return 1
 if a.prepare_goals_only:
  st.update(rc=3,goals_prepared=True,prepared_modules={n:modules[n]for n in goalnames},generations=M['generations'],models_state_sha256=sha(models/'status.json'));save();print('prepared native goal definitions',len(done),'field proofs executed: 0');return 3
 allow={x.split('#',1)[0].strip()for x in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()};items=sorted(M['fields'])
 def audit(task):
  i,keys=task;head=''.join('Require '+M['fields'][k].rsplit('.',1)[0]+'.\n'for k in keys);src=head
  for k in keys:
   v,f=k.split('/');src+='Definition checked_'+v+'_'+f+' : '+M['generations'][v]['adapted_goal_module']+'.'+f+' := '+M['fields'][k]+'.\n'
  src+='Set Printing All.\n'+''.join('Print Assumptions '+M['fields'][k]+'.\n'for k in keys);file=D/('Audit'+str(i)+'.v');file.write_text(src);r,log=run(file);names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',l))and not l.startswith('Axioms')};aliases={}
  for n in names-allow:
   hits=[q for q in allow if q.endswith('.'+n)]
   if len(hits)==1:aliases[n]=hits[0]
  records=[r];aliasok=True
  if aliases:
   file=D/('Names'+str(i)+'.v');file.write_text(head+''.join('Check(eq_refl '+n+' : '+n+' = '+q+').\n'for n,q in aliases.items()));rr,_=run(file);records.append(rr);aliasok=rr['rc']==0
  names={aliases.get(n,n)for n in names};queries=log.count('Axioms:')+log.count('Closed under the global context');ok=r['rc']==0 and queries==len(keys)and not names-allow and aliasok and 'addr_of_arrow_field_inv'not in log;return keys,ok,records
 with cf.ThreadPoolExecutor(max_workers=32)as pool:
  for keys,ok,records in pool.map(audit,[(i//16,items[i:i+16])for i in range(0,len(items),16)]):st['commands']+=records;st['audited'if ok else'failed']+=keys;save()
 st['vc_interfaces']={v:dict(module=root,compiled=root.rsplit('.',1)[0]in done)for v,root in M.get('vc_interfaces',{}).items()};st['all_native_vc_interfaces_compiled']=len(st['vc_interfaces'])==3 and all(x['compiled']for x in st['vc_interfaces'].values());st['assumptions_passed']=not st['failed'];st['counts']={v:dict(proved=sum(k.startswith(v+'/')for k in st['audited']),total=len(g['fields']),pending=[f for f in g['fields']if v+'/'+f not in st['audited']])for v,g in M['generations'].items()};st['rc']=3 if not st['failed']else 1;save();print({v:(x['proved'],x['total'])for v,x in st['counts'].items()});return st['rc']
if __name__=='__main__':sys.exit(main())
