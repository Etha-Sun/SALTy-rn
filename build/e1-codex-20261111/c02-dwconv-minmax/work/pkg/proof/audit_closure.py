#!/usr/bin/env python3
"""Audit complete callee contracts, full caller domain, observation, and C calls."""
import argparse,pathlib,re,json,hashlib
p=argparse.ArgumentParser();p.add_argument('--qcp-root',required=True);a=p.parse_args()
P=pathlib.Path(__file__).resolve().parents[1];qcp=pathlib.Path(a.qcp_root)
contracts=json.loads((P/'contracts/model/kernel-contracts.json').read_text())
pairs=json.loads((P/'contracts/model/pair-contracts.json').read_text())
library=json.loads((P/'ledger.json').read_text())['library'];lib=pathlib.Path(library['root'])
def clean(s):return re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
def norm(s):return re.sub(r'\s+','',s)
def declared(s,fn):
 start=s.index('void '+fn+'(');end=s.index('*/',s.index('/*@ With',start))+2
 return s[start:end]+';\n'
def require(s):return s[s.index(' Require ')+9:s.index('\n Ensure ')].strip()
def ensure(s):return s[s.index('\n Ensure ')+9:s.index('*/',s.index('\n Ensure '))].strip()
def tokens(s):return re.findall(r'\w+|[^\s]',clean(s))
def mapping(s,m):return re.sub(r'\b\w+\b',lambda x:m.get(x.group(),x.group()),s)
def pair_function(s):return s[s.index('int equivalent('):]
records=[]
for isa,rec in pairs.items():
 public=(P/'spec'/('pair-'+isa+'.c')).read_text();unit=(P/'proof/pair'/isa/'kernel.c').read_text()
 def validate(pub,actual):
  for text in [pub,actual]:
   assert declared(text,'test_neon')==contracts['neon']
   assert declared(text,'test_rvv')==contracts[isa]
  pub=pair_function(pub);actual=pair_function(actual)
  assert require(pub)==require(actual)==rec['require']
  assert ensure(pub)==rec['public_ensure']and ensure(actual)==rec['named_ensure']
  observation=' && dw_pair_observed(DA,DB,A,B)'
  assert ensure(pub).replace(observation,'',1)==ensure(actual)
  assert pub[:pub.index('/*@ With')]==actual[:actual.index('/*@ With')]
  assert pub[pub.index('/*@ With'):pub.index('\n Require ')]==actual[actual.index('/*@ With'):actual.index('\n Require ')]
  assert tokens(pub)==tokens(actual) # Annotation changes only.
  assert tokens(pub[pub.index('*/')+2:])==tokens(rec['body'])
 validate(public,unit)
 expected=set()
 for source,D,W,O,output in [('neon','DA','WA','OA','left'),(isa,'DB','WB','OB','right')]:
  req=require(contracts[source]);parts=req.split(' && ')
  assert norm(parts[-1])=='dw_data(F)*dw_ptr_data(P)*dw_output(W,O)'
  expected|={norm(mapping(x,dict(D=D,W=W,O=O,output=output)))for x in parts[:-1]}
 actual=rec['require'].split(' && ')
 assert len(actual[:-1])==len(expected)==32
 assert set(map(norm,actual[:-1]))==expected,'caller domain differs from complete callee intersection'
 assert norm(actual[-1])=='dw_data(F)*dw_ptr_data(P)*dw_output(WA,OA)*dw_output(WB,OB)'
 mutations=[]
 for which,old,new in [('public','channels>0','channels>=0'),('public','input==dw_input(DB)','input==dw_input(DA)'),('public','dw_pair_observed(DA,DB,A,B)','1==1'),('caller',',OA),A)',',OA),OA)')]:
  text=public if which=='public'else unit;start=text.index('int equivalent(')
  assert old in text[start:];mutant=text[:start]+text[start:].replace(old,new,1)
  try:validate(mutant,unit)if which=='public'else validate(public,mutant)
  except AssertionError:mutations.append(dict(which=which,old=old,new=new,rejected=True))
  else:raise AssertionError('negative contract control accepted')
 records.append(dict(isa=isa,caller_pure_clauses=32,complete_domain_intersection=True,body_tokens_identical=True,callee_contracts_byte_equal=True,mutations=mutations))
assert(P/'spec.c').read_bytes()==(P/'spec/pair-rvv128.c').read_bytes()
for isa in ['neon','rvv128','rvv256','rvv512']:
 fn='test_neon'if isa=='neon'else'test_rvv';raw=(qcp/isa/'kernel.i').read_text();text=clean(raw)
 start=text.index('void '+fn+'(');body=text[start:]
 calls=set(re.findall(r'\b(\w+)\s*\(',body))-{'if','for','while','sizeof',fn}
 defs=set(re.findall(r'\b(\w+)\s*\([^;{}]*\)\s*\{',text))-{'if','for','while','switch'}
 assert defs=={fn},(isa,'unexpected C-body helper',defs)
 header=lib/('neon/neon_contracts.h'if isa=='neon'else'rvv/rvv_contracts_vlen'+isa[3:]+'.h')
 library_text=clean(header.read_text())
 unit=(P/'proof/units'/isa/'kernel.c').read_text();assert '#include "'+str(header)+'"'in unit
 assert 'void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */;'in unit
 for call in calls:
  assert re.search(r'\b'+re.escape(call)+r'\s*\([^;{}]*\)\s*;',text[:start]),(isa,'undeclared call',call)
  if call!='qcp_assert':assert re.search(r'\b'+re.escape(call)+r'\s*\(',library_text),(isa,'not in pinned uniform library',call)
 records.append(dict(isa=isa,functions_with_body=sorted(defs),calls=sorted(calls),trusted_assertion='qcp_assert: precondition c!=0 discharged by C VCs; standard assert has no effect on this path',other_callees='bodyless pinned intrinsic/copy contracts',C_body_helpers=[]))
print(json.dumps(dict(passed=True,records=records),indent=2))
