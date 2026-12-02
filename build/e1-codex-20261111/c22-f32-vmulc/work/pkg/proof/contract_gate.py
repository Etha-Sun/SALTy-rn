"""Full signature+contract equality, mutation rejection, and body-call closure."""
import argparse,json,re,subprocess
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--run-dir',type=Path,required=True);p.add_argument('--lib',type=Path,required=True);a=p.parse_args();rd=a.run_dir.resolve();lib=a.lib.resolve()
def normalize(s):return re.sub(r'\s+','',s)
def contract(text,name):
 m=re.search(r'\b(?:void|int|size_t)\s+'+re.escape(name)+r'\s*\(',text)
 assert m,name
 q=text.index('/*@',m.start());end=text.index('*/',q)+2
 assert 'Require' in text[q:end] and 'Ensure' in text[q:end],name
 return normalize(text[m.start():end])
def compare(x,y,name):return contract(x,name)==contract(y,name)
def mutation_checks(x,y,name):
 assert compare(x,y,name)
 needle=contract(y,name)
 # Exercise the same extraction/comparison path on signature and both sides of the contract.
 start=re.search(r'\b(?:void|int|size_t)\s+'+re.escape(name)+r'\s*\(',y).start();end=y.index('*/',y.index('/*@',start))+2
 raw=y[start:end];count=0
 for token in ['Require','Ensure',name]:
  changed=y[:start]+raw.replace(token,token+'_MUTANT',1)+y[end:]
  try:equal=compare(x,changed,name)
  except (AssertionError,ValueError):equal=False
  assert not equal,(name,token);count+=1
 assert compare(x,re.sub(r'\s+',' \n\t ',y),name)
 return count
checks=[]
for v in [128,256,512]:
 tag='' if v==128 else str(v)
 spec=(rd/('unit-spec'+tag)/'flat.c').read_text()
 plain=re.sub(r'/\*.*?\*/|//[^\n]*','',spec,flags=re.S);body=plain[plain.index('int equivalent('):];body=body[body.index('{'):]
 assert set(re.findall(r'\b(\w+)\s*\(',body))=={'test_neon','test_rvv'}
 for isa,name in [('neon','test_neon'),('rvv','test_rvv')]:
  body=(rd/('unit-'+isa+('' if isa=='neon' else tag))/'flat.c').read_text()
  count=mutation_checks(body,spec,name);checks.append(dict(vlen=v,function=name,mutations_rejected=count))
# Compare every called intrinsic to an independently preprocessed copy of its published header.
for isa,vlens in [('neon',[128]),('rvv',[128,256,512])]:
 for v in vlens:
  tag='' if v==128 else str(v);flat=(rd/('unit-'+isa+tag)/'flat.c').read_text()
  h=lib/(f'neon/neon_contracts.h' if isa=='neon' else f'rvv/rvv_contracts_vlen{v}.h')
  r=subprocess.run(['gcc','-E','-P','-CC','-nostdinc',str(h)],capture_output=True,text=True);assert r.returncode==0,r.stderr
  name='test_'+isa;body=flat[flat.index('void '+name+'('):];body=body[body.index('{'):]
  body=re.sub(r'/\*.*?\*/|//[^\n]*','',body,flags=re.S)
  calls=set(re.findall(r'\b(\w+)\s*\(',body))-{'for','while','if','sizeof','qcp_assert'}
  for op in sorted(calls):
   assert op.startswith(('qcpo_','qcp_p_','qcp_copy_','__riscv_')),op
   assert compare(r.stdout,flat,op),(isa,v,op)
  assert normalize(contract(flat,'qcp_assert'))==normalize('void qcp_assert(int c) /*@ Require c != 0 && emp Ensure emp */')
  checks.append(dict(isa=isa,vlen=v,intrinsic_call_closure=sorted(calls)))
(rd/'contract-equality.json').write_text(json.dumps(dict(passed=True,comparisons=checks),indent=2)+'\n')
print('full contracts, mutations, and intrinsic call closure passed')
