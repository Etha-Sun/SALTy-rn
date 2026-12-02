"""Literal call-contract identities and negative mutation controls."""
from pathlib import Path
import json,re,hashlib
P=Path(__file__).resolve().parents[2];B=Path(__file__).resolve().parent

def contract(text,name):
 m=re.search(r'\b(?:void|int)\s+'+re.escape(name)+r'\s*\(',text);assert m,name
 i=text.index('/*@ With',m.end());return re.match(r'/\*@ With\b.*?\*/',text[i:],re.S)[0]

def inventory(source,raw):
 code=re.sub(r'/\*.*?\*/','',source,flags=re.S);code=re.sub(r'//[^\n]*','',code)
 bodies={m[2]for m in re.finditer(r'\b([A-Za-z_]\w*)\s+([A-Za-z_]\w*)\s*\([^{};]*\)\s*\{',code)if m[2]not in ['if','while','for','switch']}
 goals=set(re.findall(r'\(\*----- Function (\w+) -----\*\)',raw));assert bodies==goals,(bodies,goals)
 fields=set(re.findall(r'^Axiom proof_of_(\w+) :',raw,re.M));assert all(any(f.startswith(n+'_')for f in fields)for n in bodies)
 return sorted(bodies)

def signature(text,name):
 m=re.search(r'\b(?:void|int)\s+'+re.escape(name)+r'\s*\(',text);assert m
 sig=text[m.start():text.index('/*@ With',m.end())]
 sig=re.sub(r'\b'+re.escape(name)+r'\b','FUNCTION',sig)
 sig=re.sub(r'\brestrict\b','',sig)
 return re.sub(r'\s+','',sig)

def check():
 M=json.loads((B/'manifest.json').read_text());units={k:(B/u['source']).read_text()for k,u in M['units'].items()};pub=(P/'igemm-spec.c').read_text();checks=[]
 def same(label,a,b):
  assert a==b,label
  # The same equality decision must reject every contract token mutation.
  mutations=[a.replace('Require','Require false &&',1),a.replace('Ensure','Ensure false &&',1)]
  assert all(x!=a and x!=b for x in mutations),label
  checks.append(dict(identity=label,sha256=hashlib.sha256(a.encode()).hexdigest(),rejected_mutations=len(mutations)))
 am=json.loads((P/'proof/reuse-igemm/manifest.json').read_text());A=(P/'proof/reuse-igemm'/am['current_generation']['unit_source']).read_text()
 BM=json.loads((P/'proof/reuse-rvv-igemm/r58-33/manifest.json').read_text())
 for v in [128,256,512]:
  cap=v//8;na='neon'+str(v);nb='rvv'+str(v);pair='pair'+str(v)
  rvv=(P/'proof/reuse-rvv-igemm/r58-33'/BM['generations'][str(v)]['unit_source']).read_text()
  same(na+' private A',contract(A,'test_neon'),contract(units[na],'test_neon'));assert signature(A,'test_neon')==signature(units[na],'test_neon')
  same(nb+' private B',contract(rvv,'test_rvv'),contract(units[nb],'test_rvv'));assert signature(rvv,'test_rvv')==signature(units[nb],'test_rvv')
  # The only instantiation is the public VLEN capacity parameter.
  canonical_a=contract(pub,'test_neon').replace('VEKTO_CAP4',str(cap))
  canonical_b=contract(pub,'test_rvv').replace('VEKTO_CAP4',str(cap))
  same(na+' canonical public',canonical_a,contract(units[na],'public_neon_igemm'));assert signature(pub,'test_neon')==signature(units[na],'public_neon_igemm')
  same(nb+' canonical public',canonical_b,contract(units[nb],'public_rvv_igemm'));assert signature(pub,'test_rvv')==signature(units[nb],'public_rvv_igemm')
  same(pair+' calls public A',contract(units[na],'public_neon_igemm'),contract(units[pair],'public_neon_igemm'));assert signature(units[na],'public_neon_igemm')==signature(units[pair],'public_neon_igemm')
  same(pair+' calls public B',contract(units[nb],'public_rvv_igemm'),contract(units[pair],'public_rvv_igemm'));assert signature(units[nb],'public_rvv_igemm')==signature(units[pair],'public_rvv_igemm')
  same(pair+' calls comparator',contract(units['comparator'],'compare_igemm'),contract(units[pair],'compare_igemm'));assert signature(units['comparator'],'compare_igemm')==signature(units[pair],'compare_igemm')
  same(pair+' pointer helper A/B',contract(units[na],'observe_pointer'),contract(units[nb],'observe_pointer'));assert signature(units[na],'observe_pointer')==signature(units[nb],'observe_pointer')
 return checks
if __name__=='__main__':print(json.dumps(check(),indent=2))
