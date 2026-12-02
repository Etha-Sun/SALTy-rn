"""Frozen per-witness proof recipes: no clock-based tactic selection.
The manifest pins direct recipes adapted from prior checked proofs; every fresh
replay checks the same goal and exact text, then asks Coq to verify every field.
"""
import functools,hashlib,json,pathlib,re
P=pathlib.Path(__file__).resolve().parents[2]
sha=lambda s:hashlib.sha256(s.encode()).hexdigest()
@functools.lru_cache(maxsize=1)
def manifest():
 m=json.loads((P/'proof/branches.json').read_text())
 assert m['schema']=='qd8-direct-recipes-v1'
 assert set(m['goal_sha256'])=={'neon','rvv128','rvv256','rvv512'}
 return m
def choose_tactic(isa,name,choices):
 record=manifest()['records'][isa+'.'+name]
 assert record['branch'] in choices,(isa,name,record['branch'])
 return choices[record['branch']]
def check_recipe(isa,name,goal,body):
 m=manifest();assert sha(goal)==m['goal_sha256'][isa],(isa,'goal inventory changed')
 assert not re.search(r'\btimeout\b',body),(isa,name,'tactic deadline forbidden')
 start=body.index('Lemma '+name+' :');stop=body.index('Print Assumptions '+name)
 assert sha(body[start:stop])==m['records'][isa+'.'+name]['proof_sha256'],(isa,name,'direct recipe changed')

def old_prop(name):
 """Reuse proof recipes at corresponding original computation stages."""
 m=re.search(r'partial_solve_wit_(\d+)',name)
 if not m:return name
 i=int(m[1]);j=i
 if 68<=i<=71:j=i+8
 elif 72<=i<=117:j=i+20
 elif 118<=i<=119:j=i+26
 elif i>=120:j=i+32
 return name[:m.start(1)]+str(j)+name[m.end(1):]
