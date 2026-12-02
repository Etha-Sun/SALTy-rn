from pathlib import Path
import re
NORM=lambda s:re.sub(r"\s+"," ",s).strip()
def header(text,name):
 m=re.search(r'\b(?:void|int|size_t)\s+'+re.escape(name)+r'\s*\([^;{}]*\)\s*/\*@(?:(?!\*/).)*\*/',text,re.S)
 if not m:raise AssertionError('Missing full contract of '+name)
 return NORM(m.group(0))

def body(text,name):
 text=re.sub(r'/\*.*?\*/|//[^\n]*','',text,flags=re.S)
 m=re.search(r'\b(?:void|int)\s+'+re.escape(name)+r'\s*\([^;{}]*\)\s*\{',text)
 assert m,name
 depth=1;i=m.end();j=i
 while depth:
  if text[j]=='{':depth+=1
  if text[j]=='}':depth-=1
  j+=1
 return text[i:j-1]

def contracts_and_closure(pkg,lib,rd):
 provider_text=(lib/'neon/neon_contracts.h').read_text()+'\n'+'\n'.join((lib/f'rvv/rvv_contracts_vlen{v}.h').read_text() for v in (128,256,512))
 used={};negative=0;calls={}
 for v in (128,256,512):
  spec=(rd/f'spec{v}/flat/kernel.c').read_text()
  for name,kernel in [('test_neon',rd/'neon/flat/kernel.c'),('test_rvv',rd/f'rvv{v}/flat/kernel.c')]:
   kh=header(kernel.read_text(),name);sh=header(spec,name);assert kh==sh,(v,name); assert header(spec.replace('Require','Require   ',1),name)==sh
   mutant=sh.replace('Ensure','Ensure 0 == 1 &&',1);assert mutant!=kh;negative+=1
 for name,unit in [('neon',rd/'neon'),*[(f'rvv{v}',rd/f'rvv{v}')for v in (128,256,512)]]:
  fn='test_neon' if name=='neon' else 'test_rvv';flat=(unit/'flat/kernel.c').read_text()
  called=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body(flat,fn)))-{'if','for','while','sizeof'}
  allowed=(lib/'neon/neon_contracts.h').read_text() if name=='neon' else (lib/f'rvv/rvv_contracts_vlen{name[3:]}.h').read_text()
  # qcp_assert is the reviewed pure guard also present verbatim in the RVV library.
  if name=='neon':allowed+='\n'+header((lib/'rvv/rvv_contracts_vlen128.h').read_text(),'qcp_assert')+';'
  for c in called:
   got=header(flat,c);want=header(allowed,c);assert got==want,(name,c)
   assert got.replace('Ensure','Ensure 0 == 1 &&',1)!=want;negative+=1
  used[name]=sorted(called);calls[fn]=sorted(called)
 for v in (128,256,512):
  flat=(rd/f'spec{v}/flat/kernel.c').read_text()
  for fn,want in [('c30_same',{'if','for'}),('c30_equivalent',{'test_neon','test_rvv','c30_same'}),('c30_witness',{'c30_equivalent'})]:
   called=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body(flat,fn)))-{'if','for','while','sizeof'}
   assert called <= (want-{'if','for'}),(fn,called)
   if fn=='c30_equivalent':assert called==want
   calls[f'{fn}_{v}']=sorted(called)
 return dict(providers=used,calls=calls,negative_contract_mutations_rejected=negative)

def audit_assumptions(text,allowlist,expected):
 allowed={l.split('#')[0].strip().split()[0] for l in allowlist.read_text().splitlines() if l.split('#')[0].strip()}
 seen=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',text,re.M))-{'Axioms'}
 assert 'addr_of_arrow_field_inv' not in text
 assert not seen-allowed,sorted(seen-allowed)
 assert text.count('Closed under the global context')+text.count('Axioms:')==expected
 return sorted(seen)
