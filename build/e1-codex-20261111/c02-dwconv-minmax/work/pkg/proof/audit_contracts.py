#!/usr/bin/env python3
"""Byte comparison, negative mutation controls, and C-token conservation."""
import pathlib,json,re,hashlib
P=pathlib.Path(__file__).resolve().parents[1]
def strip_comments(s):return re.sub(r'/\*.*?\*/|//[^\n]*','',s,flags=re.S)
def function_tokens(s,fn):
 s=strip_comments(s);s=s[s.index('void '+fn+'('):]
 return re.findall(r'\w+|[^\s]',s)
def actual_contract(s,fn):
 a=s.index('void '+fn+'(');b=s.index('*/',s.index('/*@ With',a))+2
 return s[a:b]+';\n'
def same(a,b):return a==b
records=[]
expected=json.loads((P/'contracts/model/kernel-contracts.json').read_text())
for isa,wanted in expected.items():
 fn='test_neon' if isa=='neon' else 'test_rvv'
 unit=(P/'proof/units'/isa/'kernel.c').read_text()
 got=actual_contract(unit,fn);assert same(got,wanted),isa+': unit contract'
 public=(P/'spec'/('contracts-'+isa+'.h')).read_text()
 assert same(public,wanted),isa+': public declaration'
 mutations=[]
 for old,new in [('channels>0','channels>=0'),(',O2) &&',',O) &&')]:
  assert old in wanted
  mutant=wanted.replace(old,new,1);assert not same(got,mutant)
  mutations.append(dict(old=old,new=new,rejected=True))
 source=P/('proof/lowered/neon/neon.normalized.c' if isa=='neon' else 'proof/lowered/rvv/f32-dwconv-minmax.Bopt-rvv.lowered.c')
 assert function_tokens(unit,fn)==function_tokens(source.read_text(),fn),isa+': C tokens changed'
 records.append(dict(isa=isa,whole_signature_contract_sha256=hashlib.sha256(got.encode()).hexdigest(),mutations=mutations,C_tokens_equal=True))
print(json.dumps(dict(passed=True,records=records),indent=2))
