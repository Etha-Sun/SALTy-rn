#!/usr/bin/env python3
"""Inventory current compiled sources; final cold module replay remains required."""
import argparse,hashlib,json,re
from pathlib import Path
a=argparse.ArgumentParser();a.add_argument('--proof-dir',required=True);a.add_argument('--out',required=True);args=a.parse_args();D=Path(args.proof_dir).resolve();goal=(D/'flat_goal.v').read_text();actual=dict(re.findall(r'^Axiom (proof_of_\w+)\s*:\s*(\w+)\.',goal,re.M));chosen={}
for f in sorted(D.glob('*.v'),key=lambda p:p.stat().st_mtime_ns):
 vo=f.with_suffix('.vo')
 if not vo.exists()or vo.stat().st_mtime_ns<f.stat().st_mtime_ns:continue
 t=f.read_text();code=re.sub(r'\(\*.*?\*\)','',t,flags=re.S)
 if re.search(r'\b(Admitted|admit|Abort|Axiom|Parameter|Conjecture|timeout)\b|addr_of_arrow_field_inv',code):continue
 for name,g in re.findall(r'Lemma (proof_of_\w+)\s*:\s*(\w+)\s*\.',code):
  if actual.get(name)==g:chosen[name]=dict(field=name,goal=g,file=str(f),sha256=hashlib.sha256(f.read_bytes()).hexdigest())
s=dict(partial=True,whole_kernel_verified=False,total_fields=len(actual),candidate_count=len(chosen),goal_sha256=hashlib.sha256((D/'flat_goal.v').read_bytes()).hexdigest(),candidates=chosen,missing=sorted(set(actual)-set(chosen)));Path(args.out).write_text(json.dumps(s,indent=2)+'\n');print('current compiled source coverage',len(chosen),'/',len(actual))
