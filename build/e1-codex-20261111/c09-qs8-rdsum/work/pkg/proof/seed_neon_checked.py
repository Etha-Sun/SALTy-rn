#!/usr/bin/env python3
"""Recheck existing proof sources against a different, freshly generated actual NEON goal."""
import argparse,concurrent.futures as cf,hashlib,json,re,subprocess,time
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--jobs',type=int,default=32);a.add_argument('--proof-dir',required=True);a.add_argument('--selection',required=True);args=a.parse_args();assert args.jobs==32
D=Path(args.proof_dir).resolve();base=json.load(open(D/'status.json'));assert base['base_passed'];prefix=base['records'][0]['command'][:-1];prefix[1]='180';prefix.insert(1,'--kill-after=5s')
actual=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',(D/'flat_goal.v').read_text(),re.M));selection=json.load(open(args.selection));sources={};owners={}
for name,e in selection['candidates'].items():
 if actual.get(name)!=e['goal']:continue
 source=Path(e['file']);assert hashlib.sha256(source.read_bytes()).hexdigest()==e['sha256'];file='seed_'+e['sha256'][:12]+'_'+source.name;sources[file]=source.read_text();owners.setdefault(file,[]).append(name)
for f,s in sources.items():(D/f).write_text(s)
def run(f):
 cmd=prefix+[f];t=time.monotonic();r=subprocess.run(cmd,cwd=D,capture_output=True,text=True);(D/(f+'.log')).write_text(r.stdout+r.stderr);print(f,r.returncode,flush=True);return dict(file=f,fields=owners[f],command=cmd,rc=r.returncode,seconds=time.monotonic()-t)
with cf.ThreadPoolExecutor(max_workers=args.jobs)as ex:records=list(ex.map(run,sorted(sources)))
proved=set(n for r in records if r['rc']==0 for n in r['fields']);st=dict(jobs=args.jobs,partial=True,whole_kernel_verified=False,total=len(actual),proved=len(proved),records=records,missing=sorted(set(actual)-proved));(D/'seed-status.json').write_text(json.dumps(st,indent=2)+'\n');raise SystemExit(3)
