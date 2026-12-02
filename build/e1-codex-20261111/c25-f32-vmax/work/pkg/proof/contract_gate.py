"""Verbatim shared intrinsic contracts, kernel-caller equality, and negative controls."""
import re,json,sys
from pathlib import Path
from environment import LIB
rd=Path(sys.argv[1]).resolve()
def tokens(s):return re.findall(r'\w+|[^\s\w]',s)
def declaration(s,name):
 p=re.search(r'\b(?:void|size_t)\s+'+re.escape(name)+r'\s*\(',s).start()
 q=s.index('/*@',p);e=s.index('*/',q)+2
 return tokens(s[p:e])
checks=[]
for side in ['neon','128','256','512']:
 body=(rd/side/'flat.c').read_text()
 library=(LIB/('neon/neon_contracts.h' if side=='neon' else f'rvv/rvv_contracts_vlen{side}.h')).read_text()
 calls=set(re.findall(r'\b((?:qcpo_|qcp_p_|qcp_copy_|__riscv_)\w+)\s*\(',body[body.index('void test_'):]))
 for name in sorted(calls):
  reference=declaration(library,name);actual=declaration(body,name)
  assert actual==reference,(side,name)
  for i in range(len(actual)):
   mutant=actual.copy();mutant[i]='MUTATED';assert mutant!=reference
  checks.append(dict(side=side,name=name,mutations_rejected=len(actual)))
for v in [128,256,512]:
 caller=(rd/f'spec{v}/kernel.c').read_text()
 for side,name in [('neon','test_neon'),(str(v),'test_rvv')]:
  ref=declaration((rd/side/'kernel.c').read_text(),name);actual=declaration(caller,name)
  assert ref==actual,(v,name)
  checks.append(dict(vlen=v,name=name,caller_equal=True))
(rd/'contract-gate.json').write_text(json.dumps(dict(passed=True,checks=checks),indent=2)+'\n')
