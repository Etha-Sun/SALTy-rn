"""Strict STANDARD allowlist audit; unique short leaves are resolved explicitly."""
import pathlib,re
from environment import ROOT
ALLOWLIST=ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt'
def audit(output,expected):
 allow={s.split('#')[0].strip().split()[0] for s in ALLOWLIST.read_text().splitlines() if s.split('#')[0].strip()}
 n=output.count('Axioms:')+output.count('Closed under the global context');assert n==expected,('assumption report count',n,expected)
 seen=set();active=False
 for line in output.splitlines():
  if line=='Axioms:':active=True;continue
  if line.startswith(('Warning:','File "','Closed under the global context')):active=False
  if active:
   match=re.match(r'^(\S+)[ \t]*:',line)
   if match:seen.add(match.group(1))
 canonical=set()
 for name in seen:
  assert name.rsplit('.',1)[-1]!='addr_of_arrow_field_inv',name
  if name in allow:canonical.add(name);continue
  candidates=[x for x in allow if '.'not in name and x.rsplit('.',1)[-1]==name]
  assert len(candidates)==1,('unallowlisted or ambiguous assumption',name)
  canonical.add(candidates[0])
 return sorted(canonical)
