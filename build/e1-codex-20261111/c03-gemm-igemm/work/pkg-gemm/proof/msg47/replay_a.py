#!/usr/bin/env python3
"""Cold recompile exact native interfaces, bindings, fields and STANDARD audits."""
from pathlib import Path
import argparse,concurrent.futures as cf,hashlib,json,re,shutil,subprocess,sys,time
P=Path(__file__).resolve().parents[2];B=P/'proof/reuse-neon'
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=8,choices=[8,32]);ap.add_argument('--models-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);start=time.monotonic();M=json.load(open(B/'manifest.json'));v='A';g=dict(M['current_generation'],fields=list(M['current_fields']),goal_module=M['current_generation']['adapted_goal_module'],binding_modules=[]);I=dict(checked=M['body_closed'],module=M['current_complete_module']);M['fields']={v:M['current_fields']};M['pending']={v:M['current_pending']};assert I['checked']and len(M['fields'][v])==883 and not M['pending'][v];assert sha(B/g['goal_source'])==g['goal_sha256']and sha(B/g['unit_source'])==g['unit_sha256'];models=a.models_dir.resolve();ms=json.load(open(models/'status.json'));assert ms['models_passed']and not ms['failed'];assert all(sha(models/e['source'])==e['sha256']for e in ms['modules'].values());env=json.load(open(P/'environment.json'));base=['/usr/bin/prlimit','--as=34359738368','--','/usr/bin/timeout','--kill-after=10','900',env['env_exec'],*env['coq_flags']]
for group in sorted({e['group']for e in ms['modules'].values()}):base+=['-Q',str(models/(group or'Root')),group]
for group in ['C03Memory','neon_array']:base+=['-Q',str(models/group),group]
allmods=M['modules'];texts={};deps={};name=r'\w+(?:\.\w+)*';req=re.compile(r'(?m)^[ \t]*(?:From\s+('+name+r')\s+)?Require(?:\s+(?:Import|Export))?\s+('+name+r'(?:[ \t\n]+'+name+r')*)\.(?=\s|$)')
def dependencies(n):
 e=allmods[n];q=B/e['source'];assert sha(q)==e['sha256'];t=q.read_text();assert not re.search(r'\b(?:Admitted|Abort)\b|\btimeout\s+\d|addr_of_arrow_field_inv',re.sub(r'\(\*.*?\*\)','',t,flags=re.S)),n;texts[n]=t;dd=set(e.get('dependencies',[]))
 for prefix,names in req.findall(t):dd.update((prefix+'.'if prefix else'')+x for x in names.split())
 # Every project Require is provided by the archive or the cold model build.
 external=set(ms['modules'])|{'C03Memory.exact_array_strategy_goal','C03Memory.exact_array_strategy_proof','neon_array.neon_array_strategy_goal','neon_array.neon_array_strategy_proof'}
 unknown={x for x in dd if x.startswith('C03')and x not in allmods and x not in external};assert not unknown,(n,unknown)
 return (dd&allmods.keys())-{n}
adapted=(B/allmods[g['goal_module']]['source']).read_text();assert adapted.replace('From '+g['goal_module'].rsplit('.',1)[0]+' Require Import Layouts.\n','',1)==(B/g['goal_source']).read_text()
roots={I['module'].rsplit('.',1)[0]}|set(g['binding_modules']);todo=list(roots);selected=set()
while todo:
 n=todo.pop()
 if n in selected:continue
 selected.add(n);deps[n]=dependencies(n);todo.extend(deps[n]-selected)
mods={}
for n in sorted(selected):
 group,leaf=n.rsplit('.',1)if'.'in n else('',n);p=D/'coq'/(group or'Root')/(leaf+'.v');p.parent.mkdir(parents=True,exist_ok=True);p.write_text(texts[n]);mods[n]=dict(source=str(p.relative_to(D)),sha256=sha(p),dependencies=sorted(deps[n]))
for group in sorted({n.rsplit('.',1)[0]if'.'in n else''for n in mods}):base+=['-Q',str(D/'coq'/(group or'Root')),group]
auditdir=D/'audit';auditdir.mkdir();base+=['-Q',str(auditdir),'C03Msg47ColdAudit'];S=dict(argv=[sys.executable,*sys.argv],jobs=a.jobs,rc=1,partial=True,formal_complete=False,goal_module=g['goal_module'],goal_sha256=g['goal_sha256'],unit_sha256=g['unit_sha256'],modules=mods,commands=[],compiled=[],failed=[],audited=[],audit_failures=[],attempt_finished=False,base_argv=base,manifest_sha256=sha(B/'manifest.json'),no_cached_vo_inputs=True,public_caller_closed=False)
def save():
 S['seconds']=time.monotonic()-start;t=D/'status.tmp';t.write_text(json.dumps(S,indent=2)+'\n');t.replace(D/'status.json')
def run(p):
 cmd=base+[str(p)];t=time.monotonic()
 try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=930);rc,log=r.returncode,r.stdout+r.stderr
 except subprocess.TimeoutExpired as ex:rc=124;log=((ex.stdout or b'')+(ex.stderr or b'')).decode(errors='replace')
 p.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,source=str(p.relative_to(D)),sha256=sha(p)),log
left=set(mods);done=set();failed=set();active={};save()
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
 while left or active:
  blocked={n for n in left if deps[n]&failed};left-=blocked;failed|=blocked
  ready=sorted(n for n in left if deps[n]<=done)
  for n in ready[:a.jobs-len(active)]:left.remove(n);active[pool.submit(run,D/mods[n]['source'])]=n
  if not active:assert not left,('dependency cycle',left);break
  finished,_=cf.wait(active,timeout=20,return_when=cf.FIRST_COMPLETED)
  for f in finished:
   n=active.pop(f);r,_=f.result();S['commands'].append(r);(done if not r['rc']else failed).add(n)
  S.update(compiled=sorted(done),failed=sorted(failed),pending=sorted(left));save()
assert not failed,sorted(failed)[:10]
allow={l.split('#',1)[0].strip()for l in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()}-{''};assert sha(P/'proof/assumptions-allowlist.txt')=='c68d3f71f5161b757ad0074cf124238ea5ee5f69bfc86fa836cf46e6582eaedc';fields=g['fields']
def audit(task):
 i,ff=task;head='Require '+g['goal_module']+'.\nRequire '+I['module'].rsplit('.',1)[0]+'.\n';src=head+'Set Printing All.\n'+''.join('Definition checked_'+f+' : '+g['goal_module']+'.'+f+' := '+I['module']+'.proof_of_'+f+'.\nPrint Assumptions checked_'+f+'.\n'for f in ff);p=auditdir/f'Audit{i}.v';p.write_text(src);r,log=run(p);records=[r];names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s+:',l))and not l.startswith('Axioms')};aliases={}
 for n in names-allow:
  hits=[x for x in allow if x.endswith('.'+n)]
  if len(hits)==1:aliases[n]=hits[0]
 if aliases:
  p=auditdir/f'Names{i}.v';p.write_text(head+''.join('Check(eq_refl '+n+' : '+n+' = '+x+').\n'for n,x in aliases.items()));rr,_=run(p);records.append(rr)
 names={aliases.get(n,n)for n in names};ok=all(not e['rc']for e in records)and not names-allow and log.count('Axioms:')+log.count('Closed under the global context')==len(ff)and'addr_of_arrow_field_inv'not in log;return ff,ok,records
with cf.ThreadPoolExecutor(max_workers=a.jobs)as pool:
 for ff,ok,records in pool.map(audit,[(i//16,fields[i:i+16])for i in range(0,len(fields),16)]):S['audited'if ok else'audit_failures']+=ff;S['commands']+=records;save()
S.update(attempt_finished=True,native_interface_complete=not S['audit_failures']and len(S['audited'])==883,source_transport_checked=all(n in done for n in g['binding_modules']),standard_allowlist_checked=not S['audit_failures']);S['rc']=3 if S['native_interface_complete']else 1;save();print('A cold',v,len(done),len(S['audited']),len(S['audit_failures']));sys.exit(S['rc'])
