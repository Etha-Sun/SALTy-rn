"""Literal contracts, signatures, struct layout, mutation controls and body inventory."""
from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parents[3];B=Path(__file__).resolve().parent
strip=lambda t:re.sub(r'/\*.*?\*/|//[^\n]*','',t,flags=re.S)
def contract(s,n):
 m=re.search(r'\b(?:void|int)\s+'+n+r'\s*\(',s);assert m,n;i=s.index('/*@ With',m.end());return re.match(r'/\*@ With\b.*?\*/',s[i:],re.S)[0]
def signature(s,n):
 m=re.search(r'\b(?:void|int)\s+'+n+r'\s*\(',s);assert m;t=s[m.start():s.index('/*@ With',m.end())];t=re.sub(r'\b'+n+r'\b','FUNCTION',t);t=re.sub(r'\brestrict\b','',t);return re.sub(r'\s+','',t)
def inventory(s,g):
 t=strip(s);bodies={m[2]for m in re.finditer(r'\b([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\s*\([^{};]*\)\s*\{',t)if m[2]not in ['if','while','for','switch']};goals=set(re.findall(r'\(\*----- Function (\w+) -----\*\)',g));assert bodies==goals,(bodies,goals);return sorted(bodies)
def check():
 M=json.load(open(B/'manifest.json'));NM=json.load(open(P/'proof/reuse-rvv-gemm/msg46-native/manifest.json'));units={n:(B/u['source']).read_text()for n,u in M['units'].items()};spec=(P/'spec.c').read_text();A=(P/'proof/reuse-neon/current-unit.c').read_text();checks=[]
 def same(n,a,b):
  assert a==b,n
  mutations=[a.replace('Require','Require false &&',1),a.replace('Ensure','Ensure false &&',1)];assert all(v!=a and v!=b for v in mutations),n;checks.append(n)
 same('canonical A/B',contract(spec,'test_neon'),contract(spec,'test_rvv'))
 for v in ['128','256','512']:
  for side in ['neon','rvv']:
   label=side+v;name='test_'+side;pub='public_'+side+'_gemm';source=A if side=='neon'else(P/'proof/reuse-rvv-gemm/msg46-native'/NM['generations'][v]['unit_source']).read_text();same(label+' private',contract(source,name),contract(units[label],name));assert signature(source,name)==signature(units[label],name)
   canonical=contract(spec,name).replace('VEKTO_CAP2',str(int(v)//16)).replace('VEKTO_CAP4',str(int(v)//8));same(label+' canonical',canonical,contract(units[label],pub));assert signature(spec,name)==signature(units[label],pub)
   same('pair'+v+' calls '+side,contract(units[label],pub),contract(units['pair'+v],pub));assert signature(units[label],pub)==signature(units['pair'+v],pub)
  same('pair'+v+' calls comparator',contract(units['comparator'],'compare_igemm'),contract(units['pair'+v],'compare_igemm'));assert signature(units['comparator'],'compare_igemm')==signature(units['pair'+v],'compare_igemm')
  for side in ['neon','rvv']:same(side+v+' pointer helper',contract(units['neon128'],'observe_pointer'),contract(units[side+v],'observe_pointer'))
 for n,u in M['units'].items():
  assert hashlib.sha256((B/u['source']).read_bytes()).hexdigest()==u['source_sha256'];assert hashlib.sha256((B/u['raw_goal']).read_bytes()).hexdigest()==u['raw_goal_sha256'];inventory(units[n],(B/u['raw_goal']).read_text())
  layout=re.search(r'struct\s+xnn_f32_minmax_params\s*\{.*?\};',strip(units[n]),re.S);expected=re.search(r'struct\s+xnn_f32_minmax_params\s*\{.*?\};',strip(spec),re.S);assert layout and expected and re.sub(r'\s+','',layout[0])==re.sub(r'\s+','',expected[0])
 return checks
if __name__=='__main__':print('contract identities and negative controls',len(check()))
