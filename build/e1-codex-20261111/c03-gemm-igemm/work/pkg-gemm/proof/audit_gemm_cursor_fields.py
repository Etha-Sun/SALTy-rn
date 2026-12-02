from pathlib import Path
import json,re,sys,subprocess,time,concurrent.futures as cf,hashlib,argparse
ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--source-run',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();assert a.jobs==32;B=a.source_run.resolve();S=json.loads((B/'status.json').read_text());assert S['attempt_finished']and S['coq_executed']and '--as=34359738368'in S['base_argv'];D=a.run_dir.resolve();D.mkdir(exist_ok=False);base=S['base_argv']+['-Q',str(D),'C03Msg43Audit'];base[base.index('/usr/bin/timeout')+2]='300';fields=sorted(S['compiled']);allow={l.split('#',1)[0].strip()for l in Path(__file__).resolve().with_name('assumptions-allowlist.txt').read_text().splitlines()};allow.discard('');st=dict(rc=1,jobs=32,partial=True,formal_complete=False,source_run=str(B),source_status_sha256=hashlib.sha256((B/'status.json').read_bytes()).hexdigest(),audited=[],failed=[],commands=[])
def run(p):
 cmd=base+[str(p)];t=time.monotonic();r=subprocess.run(cmd,capture_output=True,text=True,timeout=325);log=r.stdout+r.stderr;p.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=r.returncode,seconds=time.monotonic()-t),r.stdout
def one(task):
 i,ff=task;head='Require '+S['goal_module']+'.\n'+''.join('Require '+S['proof_modules'][f]+'.\n'for f in ff);src=head+''.join('Definition checked_'+f+' : '+S.get('goal_module','C03IgemmNew.unit_goal')+'.'+f+' := '+S['proof_modules'][f]+'.proof_of_'+f+'.\n'for f in ff)+'Set Printing All.\n'+''.join('Print Assumptions '+S['proof_modules'][f]+'.proof_of_'+f+'.\n'for f in ff);p=D/f'Audit{i}.v';p.write_text(src);rec,log=run(p);rr=[rec];names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s+:',l))and not l.startswith('Axioms')};aliases={}
 for n in names-allow:
  hits=[a for a in allow if a.endswith('.'+n)]
  if len(hits)==1:aliases[n]=hits[0]
 if aliases:
  p=D/f'Names{i}.v';p.write_text(head+''.join('Check(eq_refl '+n+' : '+n+' = '+a+').\n'for n,a in aliases.items()));r,_=run(p);rr.append(r)
 names={aliases.get(n,n)for n in names};ok=all(r['rc']==0 for r in rr)and not names-allow and log.count('Axioms:')+log.count('Closed under the global context')==len(ff)and 'addr_of_arrow_field_inv'not in log;return ff,ok,rr
with cf.ThreadPoolExecutor(max_workers=32)as pool:
 for ff,ok,rr in pool.map(one,[(i//16,fields[i:i+16])for i in range(0,len(fields),16)]):st['audited'if ok else'failed']+=ff;st['commands']+=rr
st['all_selected_audited']=not st['failed'];st['rc']=3 if st['all_selected_audited']else 1;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print(len(st['audited']),len(st['failed']));sys.exit(st['rc'])
