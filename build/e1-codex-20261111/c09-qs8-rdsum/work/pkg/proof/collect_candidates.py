#!/usr/bin/env python3
"""Select compiled source candidates for a later fresh replay; this is not a verification gate."""
import argparse,hashlib,json,re
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--proof-dir',required=True);a.add_argument('--out',required=True);args=a.parse_args();D=Path(args.proof_dir).resolve();goal=D/'flat_goal.v';fields=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',goal.read_text(),re.M));chosen={}
for p in D.glob('*.v'):
 vo=p.with_suffix('.vo')
 if not vo.exists()or vo.stat().st_mtime_ns<p.stat().st_mtime_ns:continue
 text=p.read_text();code=re.sub(r'\(\*.*?\*\)','',text,flags=re.S)
 if re.search(r'\b(Abort|Admitted|admit|Axiom|Parameter|Conjecture)\b',code):continue
 for name,g in re.findall(r'Lemma (proof_of_\w+)\s*:\s*(\w+)\.',code):
  if fields.get(name)!=g:continue
  entry=dict(field=name,goal=g,file=str(p),sha256=hashlib.sha256(p.read_bytes()).hexdigest(),compiled_mtime_ns=vo.stat().st_mtime_ns)
  if name not in chosen or entry['compiled_mtime_ns']>chosen[name]['compiled_mtime_ns']:chosen[name]=entry
missing=sorted(set(fields)-set(chosen));st=dict(partial=True,whole_kernel_verified=False,note='Source selection only; every candidate must be compiled again against freshly generated actual VCs',goal_sha256=hashlib.sha256(goal.read_bytes()).hexdigest(),total_fields=len(fields),candidate_count=len(chosen),candidates=chosen,missing=[dict(field=f,goal=fields[f])for f in missing]);Path(args.out).write_text(json.dumps(st,indent=2)+'\n');print('source candidates',len(chosen),'/',len(fields));print('\n'.join(x['goal']for x in st['missing']))
