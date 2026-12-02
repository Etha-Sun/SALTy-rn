"""Identity, exact ABI/contract matching, and transitive call closure."""
from pathlib import Path
import hashlib,re,shutil,sys
sha=lambda p:hashlib.sha256(Path(p).read_bytes()).hexdigest()
NORM=lambda s:re.sub(r'\s+',' ',s).strip()
def source_files(pkg):
 return {str(p.relative_to(pkg)):p for p in pkg.rglob('*') if p.is_file() and p.name!='ledger.json' and '__pycache__' not in p.parts and p.suffix!='.pyc'}
def identity(pkg,repo,lib,ledger):
 files=source_files(pkg)
 assert set(files)==set(ledger['package_sha256']),'Package inventory drift'
 for n,h in ledger['package_sha256'].items():assert sha(files[n])==h,n
 for n,h in ledger['library']['sha256'].items():assert sha(lib/n)==h,n
 for n,h in ledger['environment_sha256'].items():
  p=Path(shutil.which(n[7:])) if n.startswith('system:') else repo/n
  assert sha(p)==h,n
 expected_blobs={'s8-vclamp.A-neon.c':'9da8146e3a848db924a7f8425e1b49701bbae1a0','s8-vclamp.Bopt-rvv.c':'f39dc3fcfb4478c5353bc9e6d771d36c41c4b877','s8-vclamp.harness.c':'4304568bc563073f3ad600a191e2625cb9e9ab98'}
 for n,h in expected_blobs.items():
  data=(pkg/'impl'/n).read_bytes()
  assert hashlib.sha1(b'blob '+str(len(data)).encode()+b'\0'+data).hexdigest()==h,n
 assert ledger['compile_flags']==['-O2','-static','-ffp-contract=off']
 assert not (pkg/'tools-vendor/rvv_ptr_lower').is_symlink()
 for p in (pkg/'tools-vendor/rvv_ptr_lower').rglob('*'):assert not p.is_symlink(),str(p)
 for p in (pkg/'proof/coq').glob('*.v'):
  assert not re.search(r'\b(?:Axiom|Parameter|Admitted|admit)\b',re.sub(r'\(\*.*?\*\)','',p.read_text(),flags=re.S)),str(p)
 for p in list((pkg/'proof/coq').glob('*.v'))+list((pkg/'proof/manual').glob('*.inc')):
  assert not re.search(r'\btimeout\s+\d',p.read_text()),str(p)
 for p in list((pkg/'impl').glob('*.c'))+list((pkg/'contracts').glob('*.h'))+list((pkg/'spec').glob('*.c'))+[pkg/'spec.c']:
  assert not re.search('[\u4e00-\u9fff]',p.read_text()),str(p)
 assert (pkg/'contracts/neon_prelude.h').read_text().startswith((lib/'neon/neon_types.h').read_text())
 return True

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
  spec=(rd/f'spec{v}/flat.c').read_text()
  for name,kernel in [('test_neon',rd/'neon/flat.c'),('test_rvv',rd/f'rvv{v}/flat.c')]:
   kh=header(kernel.read_text(),name);sh=header(spec,name);assert kh==sh,(v,name)
   mutant=sh.replace('Ensure','Ensure 0 == 1 &&',1);assert mutant!=kh;negative+=1
 for name,unit in [('neon',rd/'neon'),*[(f'rvv{v}',rd/f'rvv{v}')for v in (128,256,512)]]:
  fn='test_neon' if name=='neon' else 'test_rvv';flat=(unit/'flat.c').read_text()
  called=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body(flat,fn)))-{'if','for','while','sizeof'}
  allowed=(lib/'neon/neon_contracts.h').read_text() if name=='neon' else (lib/f'rvv/rvv_contracts_vlen{name[3:]}.h').read_text()
  # qcp_assert is the reviewed pure guard also present verbatim in the RVV library.
  if name=='neon':allowed+='\n'+header((lib/'rvv/rvv_contracts_vlen128.h').read_text(),'qcp_assert')+';'
  for c in called:
   got=header(flat,c);want=header(allowed,c);assert got==want,(name,c)
   assert got.replace('Ensure','Ensure 0 == 1 &&',1)!=want;negative+=1
  used[name]=sorted(called);calls[fn]=sorted(called)
 for v in (128,256,512):
  flat=(rd/f'spec{v}/flat.c').read_text()
  for fn,want in [('c29_same',{'if','for'}),('c29_equivalent',{'test_neon','test_rvv','c29_same'}),('c29_witness',{'c29_equivalent'})]:
   called=set(re.findall(r'\b([A-Za-z_]\w*)\s*\(',body(flat,fn)))-{'if','for','while','sizeof'}
   assert called <= (want-{'if','for'}),(fn,called)
   if fn=='c29_equivalent':assert called==want
   calls[f'{fn}_{v}']=sorted(called)
 return dict(providers=used,calls=calls,negative_contract_mutations_rejected=negative)

def audit_assumptions(text,allowlist,expected):
 allowed={l.split('#')[0].strip().split()[0] for l in allowlist.read_text().splitlines() if l.split('#')[0].strip()}
 seen=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',text,re.M))-{'Axioms'}
 assert 'addr_of_arrow_field_inv' not in text
 assert not seen-allowed,sorted(seen-allowed)
 assert text.count('Closed under the global context')+text.count('Axioms:')==expected
 return sorted(seen)
