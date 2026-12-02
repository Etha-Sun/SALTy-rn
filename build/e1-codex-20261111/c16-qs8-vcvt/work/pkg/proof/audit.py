#!/usr/bin/env python3
"""Actual-input contract equality, negative controls, B1 and assumption audits."""
import argparse,hashlib,json,re,sys
from pathlib import Path
from lib import contract_eq,scan_goal
PKG=Path(__file__).resolve().parents[1]
def assumptions(text,expected,allow):
 blocks=text.count('Axioms:')+text.count('Closed under the global context')
 assert blocks==expected,(blocks,expected)
 seen={m[1] for m in re.finditer(r'^(\S+)\s*:',text,re.M) if m[1] not in ['Axioms','Warning']}
 aliases={s.rsplit('.',1)[-1] for s in allow}
 assert not any('addr_of_arrow_field_inv' in s for s in seen)
 assert all(s in allow or ('.' not in s and s in aliases) for s in seen),sorted(seen-allow-aliases)
 return sorted(seen)
def contract_pair(a,b,name):
 ca=contract_eq.extract(a,name)[0];cb=contract_eq.extract(b,name)[0]
 assert contract_eq.equal(ca,cb),name+' callee/caller mismatch'
 assert contract_eq.equal(ca,contract_eq.extract(contract_eq.whitespace_variant(b,name),name)[0])
 # Mutations preserve a declaration and alter one actual signature/spec token.
 variants=[]
 def mutate(label,offset,width,new):
  mutant=cb[:offset]+new+cb[offset+width:]
  assert not contract_eq.equal(ca,mutant),(name,label)
  # Exercise the same unique-declaration extractor on every valid mutant.
  mutated_name=name[:-1]+'X' if label=='name' else name
  contract_eq.extract(mutant+';',mutated_name)
  variants.append(label)
 mutate('name',cb.index(name),len(name),name[:-1]+'X')
 r=cb.index('Require');e=cb.index('Ensure')
 d=re.search(r'\d',cb[r:e]);assert d
 mutate('Require digit',r+d.start(),1,str((int(d[0])+1)%10))
 op=re.search(r'<=|>=|!=|==',cb[r:e]);assert op
 mutate('Require comparison',r+op.start(),len(op[0]),{'<=':'<','>=':'>','!=':'==','==':'!='}[op[0]])
 if 'cvt_values' in cb[e:]:mutate('Ensure model function',cb.index('cvt_values',e),len('cvt_values'),'cvt_valueX')
 elif '__return' in cb[e:]:
  d=re.search(r'\d',cb[e:]);mutate('Ensure return',e+d.start(),1,'0' if d[0]!='0' else '1')
 else:mutate('Ensure heap',cb.index('emp',e),3,'TT')
 if 'const' in cb[:r]:mutate('signature qualifier',cb.index('const'),len('const'),'')
 if 'With' in cb:
  w=cb.index('With');v=re.search(r'\((\w+)\s*:',cb[w:r]);assert v
  mutate('With variable',w+v.start(1),len(v[1]),v[1]+'X')
 return dict(name=name,sha256=hashlib.sha256(ca.encode()).hexdigest(),negative_controls=variants,whitespace_control=True)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',type=Path,required=True);a=ap.parse_args();rd=a.run_dir.resolve()
 st=dict(argv=[sys.executable]+sys.argv,passed=False,contracts=[],b1=[],assumptions=[])
 try:
  spec=(rd/'spec/spec/flat.c').read_text()
  for side,d,name in [('neon','neon','test_neon'),('rvv','rvv128','test_rvv'),('rvv','rvv256','test_rvv'),('rvv','rvv512','test_rvv')]:st['contracts'].append(contract_pair((rd/d/'flat.c').read_text(),spec,name))
  st['contracts'].append(contract_pair((rd/'spec/compare/flat.c').read_text(),spec,'compare_outputs'))
  # The assert declaration is common in each kernel and has its own checked body.
  body=(rd/'spec/assert/flat.c').read_text()
  for d in ['neon','rvv128','rvv256','rvv512']:
   st['contracts'].append(contract_pair((rd/d/'flat.c').read_text(),body,'qcp_assert'))
  allow={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  for d in ['neon','rvv128','rvv256','rvv512','spec/spec','spec/compare','spec/assert']:
   p=rd/d/'qcp/flat_goal.v';n,bad,nat=scan_goal.scan_file(p);assert not bad,(d,bad)
   st['b1'].append(dict(unit=d,vc_count=n,points_to_atoms=nat,duplicate_vcs=len(bad),scope='textual points-to and UndefStructPred; arrays not covered'))
   p=rd/'vcs'/d;state=json.loads((p/'status.json').read_text());assert state['passed']
   st['assumptions'].append(dict(unit=d,names=assumptions((p/'FinalCheck.log').read_text(),len(state['required']),allow)))
  st['passed']=True
 except Exception as e:st['error']=repr(e);print(repr(e))
 (rd/'audit.json').write_text(json.dumps(st,indent=2)+'\n')
 return 0 if st['passed'] else 1
if __name__=='__main__':sys.exit(main())
