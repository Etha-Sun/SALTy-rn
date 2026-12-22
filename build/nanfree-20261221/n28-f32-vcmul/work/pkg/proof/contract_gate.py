"""Compare the authoritative library and caller contracts byte for byte."""
import re
from pathlib import Path

def declaration(text,name):
 m=re.search(r'\b(?:void|size_t|int|float)\s+'+re.escape(name)+r'\s*\(',text)
 assert m,name
 c=text.index('/*@',m.start());end=text.index('*/',c)+2
 return text[m.start():end]

def check_library(authority,unit,names):
 rows=[]
 for name in sorted(names):
  a=declaration(authority,name);b=declaration(unit,name)
  assert a==b,('library contract mismatch',name)
  mutations=[]
  for token in ['Require','Ensure']:
   mutant=unit.replace(b,b.replace(token,token+' 0 == 1 &&',1),1)
   try: assert declaration(authority,name)==declaration(mutant,name)
   except AssertionError: mutations.append(token)
   else: raise AssertionError(('mutation accepted',name,token))
  rows.append(dict(function=name,byte_equal=True,mutations_rejected=mutations))
 return rows

def check_caller(neon,rvv,spec):
 rows=[]
 for name,source in [('test_neon',neon),('test_rvv',rvv)]:
  a=declaration(source,name);b=declaration(spec,name)
  # A has restrict on params; both declarations originate from the same unit.
  assert a==b,(name,'caller contract mismatch')
  for token in ['Require','Ensure']:
   bad=spec.replace(b,b.replace(token,token+' 0 == 1 &&',1),1)
   try:assert declaration(source,name)==declaration(bad,name)
   except AssertionError:pass
   else:raise AssertionError(('caller mutation accepted',name,token))
  rows.append(dict(function=name,byte_equal=True,mutations_rejected=2))
 return rows
