#!/usr/bin/env python3
import argparse,json,re,sys
from pathlib import Path
P=Path(__file__).resolve().parent
a=argparse.ArgumentParser();a.add_argument('--minimum',type=int,required=True);a.add_argument('--out',required=True);a.add_argument('logs',nargs='+');args=a.parse_args()
allow={l.split('#')[0].strip().split()[0]for l in(P/'assumptions-allowlist.txt').read_text().splitlines()if l.split('#')[0].strip()};seen=set();blocks=0
for p in args.logs:
 active=False
 for line in Path(p).read_text().splitlines():
  if line.startswith('Axioms:'):blocks+=1;active=True
  elif line.startswith('Closed under the global context'):blocks+=1;active=False
  elif line.startswith('Warning:'):active=False
  elif active:
   m=re.match(r'^(\S+)\s*:',line)
   if m:seen.add(m[1])
canonical=set()
for n in seen:
 candidates=[x for x in allow if x.endswith('.'+n)]
 canonical.add(candidates[0]if n not in allow and len(candidates)==1 else n)
unexpected=sorted(canonical-allow);passed=blocks>=args.minimum and not unexpected and not any('addr_of_arrow_field_inv'in n for n in seen)
r=dict(passed=passed,blocks=blocks,minimum=args.minimum,seen=sorted(seen),canonical=sorted(canonical),unexpected=unexpected)
Path(args.out).write_text(json.dumps(r,indent=2)+'\n');print(json.dumps(r,indent=2));sys.exit(0 if passed else 1)
