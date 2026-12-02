"""Definitions are fingerprinted after expanding actual generated helper definitions."""
import re,hashlib

def definitions(text):return dict(re.findall(r'^Definition (\S+) :=(.*?)(?=^Definition |^Module Type)',text,re.M|re.S))
def fingerprint(name,defs):
 cache={}
 def expand(n):
  if n not in cache:
   body=defs[n]
   refs=set(re.findall(r'\btest_neon_\w+\b',body))&defs.keys()
   for r in sorted(refs):body=re.sub(r'\b'+re.escape(r)+r'\b','('+expand(r)+')',body)
   cache[n]=body
  return cache[n]
 return hashlib.sha256(re.sub(r'\s+','',expand(name)).encode()).hexdigest()
