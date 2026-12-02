#!/usr/bin/env python3
"""Independently audit exact field types and STANDARD assumptions for local GEMM merge adapters."""
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,sys,time
from pathlib import Path
P=Path(__file__).resolve().parents[1]
def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--generation',choices=['merge29b'],required=True);ap.add_argument('--replay-dir',type=Path,required=True);ap.add_argument('--run-dir',type=Path,required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32
 R=a.replay_dir.resolve();D=a.run_dir.resolve();D.mkdir(parents=True,exist_ok=False);B=P/'proof/reuse-rvv-gemm'/a.generation;M=json.loads((B/'manifest.json').read_text());S=json.loads((R/'status.json').read_text());assert S['replay_passed']and not S['failed']and not S['pending'];assert S['generation']==a.generation
 sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
 for m,e in M['modules'].items():assert S['modules'][m]['sha256']==sha(B/e['source'])==sha(R/e['source'])==e['sha256']
 exports=dict(M['fields']);exports.update({'support::'+c:c for c in M.get('support_exports',[])})
 libraries={k:max((m for m in M['modules']if c.startswith(m+'.')),key=len)for k,c in exports.items()}
 allow={x.split('#',1)[0].strip()for x in(P/'proof/assumptions-allowlist.txt').read_text().splitlines()};allow.discard('');base=S['base_argv']+['-Q',str(D),'C03GemmMergeAudit'];st=dict(argv=[sys.executable,*sys.argv],jobs=32,rc=1,partial=True,formal_complete=False,generation=a.generation,scope='independent local adapter field types and STANDARD closure; no production body or caller claim',commands=[],audits=[],audited=[],failed=[],source_state_sha256=sha(R/'status.json'),bundle_manifest_sha256=sha(B/'manifest.json'));start=time.monotonic()
 def run(p):
  cmd=base+[str(p)];t=time.monotonic()
  try:r=subprocess.run(cmd,capture_output=True,text=True,timeout=270);rc,log=r.returncode,r.stdout+r.stderr
  except subprocess.TimeoutExpired as e:rc,log=124,((e.stdout or b'')+(e.stderr or b'')).decode(errors='replace')
  p.with_suffix('.log').write_text(log);return dict(argv=cmd,rc=rc,seconds=time.monotonic()-t,log=p.with_suffix('.log').name),log
 def one(task):
  i,keys=task;header=''.join('Require '+libraries[k]+'.\n'for k in keys);text=header
  for k in keys:
   if not k.startswith('support::'):
    v,prop=k.split('/');text+='Definition checked_'+v+'_'+prop+':'+M['generations'][v]['adapted_goal_module']+'.'+prop+' := '+exports[k]+'.\n'
  text+='Set Printing All.\n'+''.join('Print Assumptions '+exports[k]+'.\n'for k in keys);p=D/f'Audit{i}.v';p.write_text(text);r,log=run(p);records=[r];names={m[1]for l in log.splitlines()if(m:=re.match(r'^(\S+)\s*:',l))and not l.startswith('Axioms')};aliases={}
  for n in names-allow:
   hits=[q for q in allow if q.endswith('.'+n)]
   if len(hits)==1:aliases[n]=hits[0]
  alias_ok=True
  if aliases:
   p=D/f'Names{i}.v';p.write_text(header+''.join('Check(eq_refl '+n+':'+n+'='+q+').\n'for n,q in aliases.items()));rr,_=run(p);records.append(rr);alias_ok=rr['rc']==0
  names={aliases.get(n,n)for n in names};queries=log.count('Axioms:')+log.count('Closed under the global context');ok=r['rc']==0 and queries==len(keys)and not names-allow and alias_ok and 'addr_of_arrow_field_inv'not in log
  return dict(fields=keys,passed=ok,queries=queries,axioms=sorted(names),verified_aliases=aliases if alias_ok else{}),records
 items=sorted(exports);tasks=[(i//16,items[i:i+16])for i in range(0,len(items),16)]
 with cf.ThreadPoolExecutor(max_workers=32)as pool:
  for result,records in pool.map(one,tasks):st['audits'].append(result);st['commands']+=records;st['audited'if result['passed']else'failed']+=result['fields'];st['seconds']=time.monotonic()-start;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 st['assumptions_passed']=not st['failed'];st['counts']={v:dict(proved=sum(k.startswith(v+'/')for k in st['audited']),total=len(g['fields']),pending=[p for p in g['fields']if v+'/'+p not in st['audited']])for v,g in M['generations'].items()};st['support_queries']=sum(k.startswith('support::')for k in st['audited']);st['rc']=3 if st['assumptions_passed']else 1;(D/'status.json').write_text(json.dumps(st,indent=2)+'\n');print('STANDARD',st['assumptions_passed'],{v:[c['proved'],c['total']]for v,c in st['counts'].items()});return st['rc']
if __name__=='__main__':sys.exit(main())
