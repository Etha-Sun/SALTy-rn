#!/usr/bin/env python3
"""Recompile the complete public IGEMM call-chain bundle and audit its actual fields."""
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[2];B=Path(__file__).resolve().parent
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--a-replay-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32
 D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);A=a.a_replay_dir.resolve();AS=json.loads((A/'status.json').read_text());assert AS['replay_passed']and not AS['failed'];M=json.loads((B/'manifest.json').read_text());mods=M['modules'];base=AS['base_argv'][:];base[1]='--as=34359738368';base[5]='300'
 from identity import check
 identities=check();st=dict(rc=1,partial=True,formal_complete=False,scope='public call-chain bundle, requiring separately checked private kernel bodies',argv=[sys.executable,*sys.argv],jobs=32,commands=[],compiled=[],failed=[],pending=sorted(mods),audited=[],identities=identities,manifest_sha256=sha(B/'manifest.json'));start=time.monotonic()
 def save():st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 save()
 for n,e in mods.items():
  p=B/e['source'];assert sha(p)==e['sha256'];t=p.read_text();assert not re.search(r'\bAdmitted\.|\bAbort\.|\btimeout\s+\d+|addr_of_arrow_field_inv',t);out=D/e['source'];out.parent.mkdir(parents=True,exist_ok=True);shutil.copyfile(p,out)
 for ns in sorted({n.rsplit('.',1)[0]for n in mods}):base+=['-Q',str(D/'coq'/Path(*ns.split('.'))),ns]
 st['base_argv']=base
 def run(p,limit=300):
  cmd=base[:];cmd[5]=str(limit);cmd+=[str(p)];t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=limit+25);rc,log=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as ex:rc,log=124,str(ex)
  p.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,source=str(p.relative_to(D)),sha256=sha(p)),log
 done=set();failed=set();left=set(mods);external=set(AS['compiled'])
 with cf.ThreadPoolExecutor(max_workers=32)as ex:
  while left:
   blocked={n for n in left if set(mods[n]['dependencies'])&failed};left-=blocked;failed|=blocked
   ready=sorted(n for n in left if set(mods[n]['dependencies'])<=done|external|{x for x in mods[n]['dependencies']if x not in mods})
   if not ready:break
   for n,(rec,_)in zip(ready,ex.map(lambda n:run(D/mods[n]['source']),ready)):
    st['commands'].append(rec);(done if rec['rc']==0 else failed).add(n);left.remove(n);st.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left));save()
 if failed or left:save();return 1
 allow={s.split('#',1)[0].strip()for s in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('')
 def audit(item):
  label,u=item;ff=u['fields'];head=''.join('Require '+m.rsplit('.',1)[0]+'.\n'for m in u['proofs'].values());p=D/('Audit_'+label+'.v');p.write_text(head+(''.join('Definition checked_'+f+' : '+u['goal_module']+'.'+f+' := '+u['proofs'][f]+'.\n'for f in ff)if u.get('goal_module')else'')+'Set Printing All.\n'+''.join('Print Assumptions '+u['proofs'][f]+'.\n'for f in ff));rec,log=run(p);records=[rec];names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',l))and not l.startswith('Axioms')};aliases={}
  for n in names-allow:
   hits=[x for x in allow if x.endswith('.'+n)]
   if len(hits)==1:aliases[n]=hits[0]
  if aliases:
   p=D/('Names_'+label+'.v');p.write_text(head+''.join('Check(eq_refl '+n+' : '+n+' = '+v+').\n'for n,v in aliases.items()));rec2,_=run(p);records.append(rec2)
  names={aliases.get(n,n)for n in names};return label,all(r['rc']==0 for r in records)and not names-allow and log.count('Axioms:')+log.count('Closed under the global context')==len(ff),records
 with cf.ThreadPoolExecutor(32)as ex:
  for label,ok,recs in ex.map(audit,list(M['units'].items())+[('witness',dict(fields=[x.rsplit('.',1)[1]for x in M['witness_lemmas']],proofs={x.rsplit('.',1)[1]:x for x in M['witness_lemmas']}))]):st['commands']+=recs;st['audited'if ok else'failed'].append(label);save()
 st['public_chain_passed']=not st['failed'];st['rc']=3 if st['public_chain_passed']else 1;save();print('public chain',st['public_chain_passed']);return st['rc']
if __name__=='__main__':raise SystemExit(main())
