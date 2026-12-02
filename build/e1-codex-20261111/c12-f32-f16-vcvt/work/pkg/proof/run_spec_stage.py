#!/usr/bin/env python3
"""Rebuild the three actual executable wrapper/comparator VC_Correct modules."""
import pathlib,json,sys,subprocess,resource,time,re,concurrent.futures
from environment import ROOT
from assumptions import audit
from gen_spec import generate,declaration
P=pathlib.Path(__file__).resolve().parents[1]
def contract_tokens(s):return re.findall(r'\w+|[^\w\s]',s)
def verify(rd,jobs,models,kernels):
 rd=pathlib.Path(rd).resolve();rd.mkdir(exist_ok=False);md=pathlib.Path(models).resolve();kernels={k:str(pathlib.Path(v).resolve()) for k,v in kernels.items()};assert jobs==32
 st=dict(argv=[sys.executable]+sys.argv,jobs=jobs,partial=True,rc=1,spec_verified=False,commands=[],profiles={});start=time.time()
 flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];env=ROOT/'.local/qcp/env-exec.sh';sd=pathlib.Path(kernels['neon'])/'strategy'
 base=['-Q',str(md/'neon'),'NeonLib','-Q',str(md/'rvv'),'VektoRvv','-Q',str(md/'spec'),'C12','-Q',str(sd),'c12_arrays']
 def lim():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 def run(cmd,log,limit=300):
  cmd=list(map(str,cmd));t=time.time()
  with pathlib.Path(log).open('w')as f:
   try:r=subprocess.run(cmd,cwd=rd,stdout=f,stderr=subprocess.STDOUT,timeout=limit,preexec_fn=lim);rc=r.returncode
   except subprocess.TimeoutExpired:rc=124
  st['commands'].append(dict(argv=cmd,rc=rc,seconds=time.time()-t,log=str(log)))
  return rc,pathlib.Path(log).read_text()
 def checked(cmd,log,limit=300):
  rc,s=run(cmd,log,limit);assert rc==0,(str(log),s[-1200:]);return s
 try:
  catalog=json.loads((P/'proof/spec/proofs.json').read_text())
  for v in [128,256,512]:
   d=rd/str(v);generate(d,v);ns='C12Spec';leaf=d/'leaf';leaf.mkdir();maps=base+['-Q',str(d),ns,'-Q',str(leaf),'SpecProof']
   canonical=(P/f'contracts/callees-vlen{v}.h').read_text()
   actual=declaration((pathlib.Path(kernels['neon'])/'kernel/unit.c').read_text(),'test_neon')+'\n'+declaration((pathlib.Path(kernels['rvv'])/str(v)/'unit.c').read_text(),'test_rvv')
   assert contract_tokens(actual)==contract_tokens(canonical)==contract_tokens((d/'callees.h').read_text())
   mutation={}
   for callee,model,other in [('test_neon','c12_amap','c12_bmap'),('test_rvv','c12_bmap','c12_amap')]:
    original=declaration(canonical,callee)
    for name,key,value in [('Require','sizeof(float)==4','sizeof(float)==8'),('Ensure',model+'(F)',other+'(F)'),('With','(F : list fp32)','(G : list fp32)'),('signature','uint16_t* output','unsigned int* output')]:
     assert key in original,(callee,name)
     mutant=original.replace(key,value,1)
     mutation[callee+'.'+name]=contract_tokens(mutant)!=contract_tokens(original)
   assert all(mutation.values())
   checked([env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'unit.c'),'--coq-output-dir='+str(d),'--coq-logic-path='+ns,'-slp',P/'proof/strategies','c12_arrays'],d/'qcp.log',600)
   checked([env]+flags+maps+[d/'unit_goal.v'],d/'goal.log')
   text=(d/'unit_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\S+) : (\S+)\.',text,re.M);assert {n for n,t in fields}==set(catalog)
   header=text[:text.index('(*----- Function')]+'\nFrom C12Spec Require Import unit_goal.\nFrom C12 Require Import SpecMemory BlockEquality.\nFrom NeonLib Require Import NeonLibFacts.\n'
   def one(nt):
    n,t=nt;p=leaf/(n+'.v');p.write_text(header+'\nLemma '+n+' : '+t+'.\nProof. '+catalog[n]['body']+'\nQed.\nPrint Assumptions '+n+'.\n');rc,out=run([env]+flags+maps+[p],leaf/(n+'.log'))
    if rc==0:audit(out,1)
    return n,rc
   with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:res=dict(pool.map(one,fields))
   st['profiles'][str(v)]=dict(results=res,contract_equality=True,mutation_rejections=mutation)
   assert all(rc==0 for rc in res.values()),res
   final=['From C12Spec Require Import unit_goal.','Require c12_arrays.c12_arrays_strategy_proof.']+['Require SpecProof.'+n+'.'for n,t in fields]+['Module Checked : C12Spec.unit_goal.VC_Correct.','Include c12_arrays_strategy_proof.']+['Definition '+n+' : '+t+' := SpecProof.'+n+'.'+n+'.'for n,t in fields]+['End Checked.']+['Print Assumptions Checked.'+n+'.'for n,t in fields]+['Print Assumptions Checked.c12_arrays_strategy'+str(i)+'_correctness.'for i in range(1,9)]
   (d/'Final.v').write_text('\n'.join(final)+'\n');out=checked([env]+flags+maps+[d/'Final.v'],d/'Final.log');audit(out,len(fields)+8);st['profiles'][str(v)]['VC_Correct']=True
  st.update(spec_verified=True,rc=3)
 except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr,flush=True)
 finally:st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st
