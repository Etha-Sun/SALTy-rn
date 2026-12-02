#!/usr/bin/env python3
"""Compile freshly generated kernel interfaces and their faithful register layouts.
This checks interface well-formedness, not VC_Correct or kernel correctness.
"""
import argparse,pathlib,json,subprocess,concurrent.futures,shutil,time,re
p=argparse.ArgumentParser();p.add_argument('--build',required=True);p.add_argument('--qcp-root',required=True);p.add_argument('--run-dir',required=True);p.add_argument('--jobs',type=int,default=32);a=p.parse_args()
assert a.jobs==32
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4];b=pathlib.Path(a.build).resolve();q=pathlib.Path(a.qcp_root).resolve();o=pathlib.Path(a.run_dir).resolve();o.mkdir(parents=True,exist_ok=True)
assert not any(o.iterdir())
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
profiles=[('neon','Neon'),('rvv128','Rvv128'),('rvv256','Rvv256'),('rvv512','Rvv512')]
extra=sum((['-Q',str(b/ns),ns]for ns in ['Dwconv','NeonLib','VektoRvv']),[])+sum((['-Q',str(b/ns),'Dwconv'+ns]for _,ns in profiles),[])
records=[]
def go(item):
 isa,ns=item;d=b/ns;d.mkdir();shutil.copyfile(P/'proof/profiles'/isa/'Registers.v',d/'Registers.v');shutil.copyfile(q/isa/'generated/kernel_goal.v',d/'kernel_goal.v')
 actual=re.findall(r'^Axiom proof_of_(\w+) :',(d/'kernel_goal.v').read_text(),re.M)
 expected=[x['name']for x in json.loads((P/'proof/profiles'/isa/'vcs/fields.json').read_text())]
 assert actual==expected,(isa,'field inventory differs')
 for name in ['Registers','kernel_goal']:
  cmd=['prlimit','--as=34359738368','timeout','1800',str(R/'.local/qcp/env-exec.sh'),'coqc',*flags,*extra,str(d/(name+'.v'))];t=time.time();c=subprocess.run(cmd,capture_output=True)
  (o/(isa+'-'+name+'.log')).write_bytes(c.stdout+c.stderr);records.append(dict(isa=isa,name=name,argv=cmd,rc=c.returncode,seconds=time.time()-t))
  if c.returncode:return False
 return True
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as pool:results=list(pool.map(go,profiles))
(o/'status.json').write_text(json.dumps(dict(jobs=a.jobs,records=records,interfaces_compiled=all(results),partial=True,passed=False,rc=3 if all(results)else 1),indent=2)+'\n')
raise SystemExit(3 if all(results)else 1)
