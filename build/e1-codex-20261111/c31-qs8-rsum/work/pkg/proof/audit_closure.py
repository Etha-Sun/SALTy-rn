#!/usr/bin/env python3
"""Close the actual caller graph with checked bodies or audited shared contracts."""
import argparse,json,re
from pathlib import Path
from environment import repo_root
from lib.c_body_audit import function_defs,callees,proved_functions,code_tokens
P=Path(__file__).resolve().parents[1];R=repo_root(P);L=R/'build/e2e3-workers-20261106/intrinsics-v1.7.4'
a=argparse.ArgumentParser();a.add_argument('--vlen',type=int,required=True);a.add_argument('--run-dir',required=True);args=a.parse_args();D=Path(args.run_dir);v=args.vlen
units=[(D/f'public{v}/kernel.c',D/f'public{v}/qcp/kernel_goal.v',D/f'public{v}-proof/status.json','whole_public_body_verified'),(D/'neon/flat.c',D/'neon/qcp/flat_goal.v',D/'neon-proof/status.json','whole_neon_body_verified'),(D/f'rvv{v}/flat.c',D/f'rvv{v}/qcp/flat_goal.v',D/f'rvv{v}-proof/status.json','whole_rvv_body_verified')]
bodies={};origins={};signatures={};texts={}
for source,goal,status,flag in units:
 assert json.loads(status.read_text()).get(flag),status
 proved=proved_functions(goal.read_text());defs=function_defs(source.read_text())
 for n,(sig,body)in defs.items():
  if n in proved:bodies[n]=body;origins[n]=str(goal);signatures[n]=sig;texts[n]=source.read_text()
 assert len(proved)==1,(source,proved)
leaves=set(re.findall(r'\b((?:qcpo_|qcp_p_|qcp_copy_|__riscv_vsetvl(?:max)?_)\w+)\s*\(', (L/'neon/neon_contracts.h').read_text()+(L/f'rvv/rvv_contracts_vlen{v}.h').read_text()))
closure={};queue=['equivalent'];norm=lambda t:re.sub(r'\s+','',t)
while queue:
 n=queue.pop()
 if n in closure:continue
 if n in leaves:closure[n]='audited shared intrinsic contract';continue
 assert n in origins,'unproved callee '+n
 kids=callees(bodies[n]);closure[n]=sorted(kids);queue+=sorted(kids)
 for child in kids-leaves:
  assert child in signatures,child
  pat=r'(?m)^[A-Za-z_][\w \t\*]*?\b'+re.escape(child)+r'\s*\([^;{}]*?\)\s*(/\*@.*?\*/)'
  decl=re.search(pat,texts[n],re.S);assert decl,(n,child)
  assert norm(decl.group())==norm(signatures[child]),'caller/callee contract mismatch '+child
# Differential tests execute the tool-generated copy implementations in actual included headers.
prepared=D/'prepared';native=(prepared/'xc/native.c').read_text();rvv=(prepared/'rvv/qs8-rsum.Bopt-rvv.lowered.c').read_text()
assert '#include "qcp_neon_ptr_ops.h"'in native and 'qcp_copy_int16x8_t('in native and 'qcp_copy_int32x4_t('in native
assert '#include "qcp_rvv_ptr_ops.h"'in rvv
assert 'qcp_p_copy_vint16m4_t('in rvv and 'qcp_p_copy_vint32m8_t('in rvv
for text in (native,rvv):assert not re.search(r'^\s*#define\s+qcp_(?:p_)?copy_',text,re.M)
for side in ('original-difftest','lowered-difftest'):
 st=json.loads((D/side/'status.json').read_text());assert st.get('difftest_passed'),side
 for item in st['records']:
  if item['label'].startswith('compile-'):
   assert all(f in item['command']for f in ['-O2','-DNDEBUG','-static','-ffp-contract=off']),item['label']
 assert any(x['label']=='negative'and x['rc']==1 for x in st['records']),side
st=dict(passed=True,vlen=v,closure=closure,proof_origins=origins,helper_bodies_executed=True)
(D/f'closure{v}.json').write_text(json.dumps(st,indent=2)+'\n');print('call closure passed',v)
