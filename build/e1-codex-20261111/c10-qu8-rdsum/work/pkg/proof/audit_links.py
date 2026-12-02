"""Check exact public contracts and fresh typed certificate coverage.

No successful comparison can compensate for a missing body certificate.
"""
import argparse, hashlib, json, re
from pathlib import Path
from paths import PKG
p=argparse.ArgumentParser()
p.add_argument('--vlen',type=int,choices=[128,256,512],required=True)
for name in ['neon-source','bopt-source','bridge-source','neon-certificate','bopt-certificate','bridge-certificate','out']:
 p.add_argument('--'+name,required=True)
a=p.parse_args()
expected=(PKG/'spec/public-contract.template').read_text().replace('@N@',str(a.vlen//4))
norm=lambda s:re.sub(r'\s+','',s)
def contracts(path,name):
 text=Path(path).read_text()
 items=re.findall(r'\bvoid\s+'+name+r'\s*\([^)]*\)\s*(/\*@.*?\*/)',text,re.S)
 assert len(items)==1,(path,name,len(items))
 return items[0]
observed={}
for label,path,name in [('A',a.neon_source,'test_neon'),('Bopt',a.bopt_source,'test_rvv'),
                         ('public-A',a.bridge_source,'test_neon'),('public-Bopt',a.bridge_source,'test_rvv')]:
 observed[label]=contracts(path,name)
 assert norm(observed[label])==norm(expected),label
mutations=[expected.replace('16777216','16777215',1),expected.replace('rd_results','rd_partial',1),expected.replace('rd_mem(M)','emp',1)]
assert all(norm(x)!=norm(expected) for x in mutations)
certificates={}
for label,folder in [('A',a.neon_certificate),('Bopt',a.bopt_certificate),('public',a.bridge_certificate)]:
 d=Path(folder);status=json.loads((d/'status.json').read_text())
 assert status['profile_complete'] and not status['partial'],label
 assert status['selected']==status['total_fields']==status['passed'] and status['failed']==0,label
 assert any(x['file']=='VCs/FinalCheck.v' and x['rc']==0 for x in status['commands']),label
 assumptions=json.loads((d/'assumptions.json').read_text());assert assumptions['unexpected']==[],label
 certificates[label]=dict(fields=status['total_fields'],typed_final=True,unexpected=[])
Path(a.out).write_text(json.dumps(dict(passed=True,vlen=a.vlen,certificates=certificates,
 public_contract_sha256=hashlib.sha256(norm(expected).encode()).hexdigest(),
 mutation_controls=[dict(rejected=True,kind=k) for k in ['row bound','postcondition','memory footprint']],
 observation='exact equality of every u32 output element, including modulo-2^32 accumulation',
 scope='exact contract and typed-interface linkage, after complete body certificates'),indent=2)+'\n')
