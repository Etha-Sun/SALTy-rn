#!/usr/bin/env python3
"""Cold public-call/comparator proofs, exact VC_Correct modules and STANDARD audits."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,sys,time
P=Path(__file__).resolve().parents[3];B=Path(__file__).resolve().parent;sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest();ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();M=json.load(open(B/'manifest.json'));model=a.models_dir.resolve();ms=json.load(open(model/'status.json'));assert ms['models_passed']and not ms['failed'];assert all(sha(model/e['source'])==e['sha256']for e in ms['modules'].values());env=json.load(open(P/'environment.json'));base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','900',env['env_exec'],*env['coq_flags']]
for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(model/(group or'Root')),group]
for group in ['C03Memory','neon_array']:base+=['-Q',str(model/group),group]
mods=M['modules'];sources={};deps={};name=r'\w+(?:\.\w+)*';req=re.compile(r'(?m)^[ \t]*(?:From\s+('+name+r')\s+)?Require(?:\s+(?:Import|Export))?\s+('+name+r'(?:[ \t\n]+'+name+r')*)\.(?=\s|$)')
for n,e in mods.items():
 p=B/e['source'];assert sha(p)==e['sha256'];t=p.read_text();assert not re.search(r'\b(?:Admitted|Abort)\b|addr_of_arrow_field_inv|\btimeout\s+\d',re.sub(r'\(\*.*?\*\)','',t,flags=re.S));dd=set()
 for pre,names in req.findall(t):dd.update((pre+'.'if pre else'')+v for v in names.split())
 external=set(ms['modules'])|{'C03Memory.exact_array_strategy_goal','C03Memory.exact_array_strategy_proof','neon_array.neon_array_strategy_goal','neon_array.neon_array_strategy_proof'};unknown={v for v in dd if v.startswith('C03')and v not in mods and v not in external};assert not unknown,(n,unknown);deps[n]=(dd&mods.keys())-{n};group,leaf=n.rsplit('.',1);q=D/'coq'/group/(leaf+'.v');q.parent.mkdir(parents=True,exist_ok=True);q.write_text(t);sources[n]=q
for group in sorted({n.rsplit('.',1)[0]for n in mods}):base+=['-Q',str(D/'coq'/group),group]
audit=D/'audit';audit.mkdir();base+=['-Q',str(audit),'C03Msg47PublicColdAudit'];S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=1,partial=True,formal_complete=False,base_argv=base,modules=mods,commands=[],compiled=[],failed=[],audited=[],audit_failures=[],interfaces={},attempt_finished=False,no_cached_vo_inputs=True)
def save():
 S['seconds']=time.monotonic()-start;q=D/'status.tmp';q.write_text(json.dumps(S,indent=2)+'\n');q.replace(D/'status.json')
def run(p):
 t=time.monotonic();cmd=base+[str(p)]
 try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=930);rc,log=r.returncode,r.stdout+r.stderr
 except subprocess.TimeoutExpired as ex:rc=124;log=((ex.stdout or b'')+(ex.stderr or b'')).decode(errors='replace')
 p.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,source=str(p.relative_to(D)),sha256=sha(p)),log
left=set(mods);done=set();failed=set();active={};save()
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
 while left or active:
  blocked={n for n in left if deps[n]&failed};left-=blocked;failed|=blocked;ready=sorted(n for n in left if deps[n]<=done)
  for n in ready[:a.jobs-len(active)]:left.remove(n);active[pool.submit(run,sources[n])]=n
  if not active:assert not left,('cycle',left);break
  fs,_=cf.wait(active,timeout=20,return_when=cf.FIRST_COMPLETED)
  for f in fs:
   n=active.pop(f);r,_=f.result();S['commands'].append(r);(done if not r['rc']else failed).add(n)
  S.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left));save()
assert not failed,sorted(failed)[:10]
for label,u in M['units'].items():
 assert sha(B/u['source'])==u['source_sha256']and sha(B/u['raw_goal'])==u['raw_goal_sha256'];fields=re.findall(r'^Axiom proof_of_(\w+) :',(B/u['raw_goal']).read_text(),re.M);assert fields and set(fields)==set(u['fields'])==set(M['fields'][label]);q=audit/('Complete_'+label+'.v');q.write_text('Require '+u['goal_module']+'.\n'+''.join('Require '+m+'.\n'for m in sorted({x.rsplit('.',1)[0]for x in M['fields'][label].values()}))+'Module Correct <: '+u['goal_module']+'.VC_Correct.\nInclude C03Memory.exact_array_strategy_proof.CheckedExact.\nInclude neon_array.neon_array_strategy_proof.\n'+''.join('Definition proof_of_'+f+' : '+u['goal_module']+'.'+f+' := '+M['fields'][label][f]+'.\n'for f in fields)+'End Correct.\n');r,_=run(q);S['commands'].append(r);assert not r['rc'],label;S['interfaces'][label]=dict(checked=True,fields=len(fields),source=str(q.relative_to(D)),sha256=sha(q));save()
allow={l.split('#',1)[0].strip()for l in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()}-{''};assert sha(P/'proof/assumptions-allowlist.txt')=='c68d3f71f5161b757ad0074cf124238ea5ee5f69bfc86fa836cf46e6582eaedc';tasks=[(label,f)for label,u in M['units'].items()for f in u['fields']]
def check(task):
 label,f=task;u=M['units'][label];m=M['fields'][label][f].rsplit('.',1)[0];q=audit/(label+'_'+f+'.v');head='Require '+u['goal_module']+'.\nRequire '+m+'.\n';q.write_text(head+'Definition checked : '+u['goal_module']+'.'+f+' := '+M['fields'][label][f]+'.\nSet Printing All.\nPrint Assumptions checked.\n');r,log=run(q);rr=[r];names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s+:',l))and not l.startswith('Axioms')};aliases={}
 for n in names-allow:
  hits=[x for x in allow if x.endswith('.'+n)]
  if len(hits)==1:aliases[n]=hits[0]
 if aliases:
  q=audit/(label+'_'+f+'_Names.v');q.write_text(head+''.join('Check(eq_refl '+n+' : '+n+' = '+x+').\n'for n,x in aliases.items()));r,_=run(q);rr.append(r)
 names={aliases.get(n,n)for n in names};ok=all(not r['rc']for r in rr)and not names-allow and log.count('Axioms:')+log.count('Closed under the global context')==1 and'addr_of_arrow_field_inv'not in log;return label+':'+f,ok,rr
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
 for key,ok,rr in pool.map(check,tasks):S['audited'if ok else'audit_failures'].append(key);S['commands']+=rr;save()
S.update(rc=3 if not S['audit_failures']else 1,attempt_finished=True,all_native_interfaces_checked=not S['audit_failures'],standard_allowlist_checked=not S['audit_failures'],public_chain_passed=not S['audit_failures']and len(tasks)==161);save();print('public cold',len(S['audited']),len(S['audit_failures']));sys.exit(S['rc'])
