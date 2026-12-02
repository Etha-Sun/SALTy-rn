from environment import repo_root
import pathlib,re
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
L=R/'build/e2e3-workers-20261106/intrinsics-v1.6'
s=(P/'impl/qs8-vmul-minmax-fp32.A-neon.c').read_text()
names=sorted(set(re.findall(r'\b(v\w+)\s*\(',s)))
h=(L/'neon/neon_contracts.h').read_text()
rows=['/* Declaration-only frontend; no intrinsic contracts are defined here. */',f'#include "{L}/neon/neon_types.h"']
for n in names:
 m=re.search(r'void qcpo_'+n+r'\(([^\n]*?)\) /\*@',h);assert m,n
 args=m[1].split(', ')
 typ='void'
 if 'qcp_r' in args[0]:
  first=args.pop(0);typ=first.split(' *')[0]
 conv=[]
 for a in args:
  a=re.sub(r'const (\w+x\w*_t) \*(\w+)',r'\1 \2',a)
  conv.append(a)
 rows.append(typ+' '+n+'('+', '.join(conv)+');')
(P/'proof/frontend/native-neon.h').write_text('\n'.join(rows)+'\n')
