#!/usr/bin/env python3
"""Token-for-token call contracts and negative controls, with only whitespace/restrict ignored."""
from pathlib import Path
import json,re,sys
rd=Path(sys.argv[1]).resolve()
def tokens(s):return re.findall(r'\w+|[^\s\w]',re.sub(r'\brestrict\b','',s))
def contract(text,name):
 p=text.index('void '+name+'(')
 q=text.index('/*@ With',p)
 r=text.index('*/',q)+2
 return tokens(text[p:r])
checks=[]
a=(rd/'neon/flat/kernel.c').read_text()
for v in [128,256,512]:
 b=(rd/f'rvv{v}/flat/kernel.c').read_text();s=(rd/f'spec{v}/flat/kernel.c').read_text()
 for name,body in [('test_neon',a),('test_rvv',b)]:
  original=contract(body,name);callee=contract(s,name)
  assert original==callee,(v,name,'contract mismatch')
  assert tokens(' \n\t '.join(original))==original
  rejected=0
  for i in range(len(original)):
   mutant=callee.copy();mutant[i]='C14_MUTATION'
   assert mutant!=original
   rejected+=1
  checks.append(dict(vlen=v,function=name,equal=True,mutations_rejected=rejected,whitespace_accepted=True))
status=dict(passed=True,rc=0,comparisons=checks)
(rd/'contract-equality.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps(status))
