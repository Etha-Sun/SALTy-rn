#!/usr/bin/env python3
"""Supplement B1 with exact textual array-base and whole-struct checks.
Only one LHS at a time is considered. This is a syntactic audit, not an alias
decision procedure. Literal zero-length arrays contribute no owned cells.
"""
import argparse
from collections import defaultdict
import json
from pathlib import Path
import re
import sys
def norm(s):return re.sub(r'\s+','',s)
def arg(s,i):
 while i<len(s) and s[i].isspace():i+=1
 start=i;depth=0;quoted=False
 while i<len(s):
  c=s[i]
  if c=='"':quoted=not quoted
  if not quoted:
   if c=='(':depth+=1
   elif c==')':
    if depth==0:break
    depth-=1
   elif c.isspace() and depth==0:break
  i+=1
 return s[start:i],i
def outer(s):
 s=norm(s)
 while s.startswith('(') and s.endswith(')'):
  depth=0;whole=True
  for i,c in enumerate(s):
   if c=='(':depth+=1
   elif c==')':depth-=1
   if depth==0 and i<len(s)-1:whole=False;break
  if not whole:break
  s=s[1:-1]
 return s
def atoms(lines):
 arrays=[];structs=[]
 for line in lines:
  m=re.search(r'\((UCharArray|UShortArray|UIntArray)\.(?:full|undef_full)\s+',line)
  if m:
   p,i=arg(line,m.end());n,i=arg(line,i)
   if outer(n)!='0':arrays.append((outer(p),outer(n)))
  m=re.search(r'\(UndefStructPred\w+\s+',line)
  if m:
   p,_=arg(line,m.end());structs.append(outer(p))
 return arrays,structs
def inspect(lines):
 arrays,structs=atoms(lines);by=defaultdict(list)
 for p,n in arrays:by[p].append(n)
 bad=[{'address':p,'lengths':ns} for p,ns in by.items() if len(ns)>1]
 for base in structs:
  for p,n in arrays:
   if '->ₛ' in p and base in p:bad.append({'whole_struct':base,'array_field':p,'length':n})
 return len(arrays),bad
def scan(path):
 name=None;lhs=[];active=False;count=0;examined=0;bad=[]
 for line in path.read_text().splitlines():
  if line.startswith('Definition '):
   name=line.split()[1];lhs=[];active=True
  elif name and line.lstrip().startswith('forall '):lhs=[];active=True
  elif name and '|--' in line:
   if active:
    count+=1;n,errors=inspect(lhs);examined+=n
    if errors:bad.append({'definition':name,'conflicts':errors})
   lhs=[];active=False
  elif active:lhs.append(line)
  if line=='.':name=None;active=False;lhs=[]
 return {'path':str(path),'lhs_blocks':count,'array_atoms':examined,'bad':bad}
def main():
 p=argparse.ArgumentParser();p.add_argument('goals',nargs='+',type=Path);a=p.parse_args()
 # Both the rejection and the zero-length positive control are exercised.
 assert inspect(['(UCharArray.full p 8 A)','** (UCharArray.undef_full p 8)'])[1]
 assert not inspect(['(UCharArray.full p 0 nil)','** (UCharArray.undef_full p 8)'])[1]
 rows=[scan(x) for x in a.goals];bad=sum(len(x['bad']) for x in rows)
 print(json.dumps({'kind':'B1-exact-array-and-struct-LHS','results':rows,'bad_count':bad,'passed':bad==0},indent=2))
 return 1 if bad else 0
if __name__=='__main__':sys.exit(main())
