#!/usr/bin/env python3
"""Compile every actual NEON obligation and a strict VC_Correct module."""
import argparse,pathlib,sys,json,subprocess,concurrent.futures,resource,shutil,time,re,hashlib
from build_models import build
from generate_neon import verify as generate
from assumptions import audit
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def verify(rd,jobs=32,models=None):
 rd=pathlib.Path(rd).resolve();assert jobs==32;assert not rd.exists()or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
 st=dict(scope='NEON whole-function VC_Correct',argv=[sys.executable]+sys.argv,jobs=jobs,partial=True,whole_pair_verified=False,neon_functional_verified=False,rc=1,commands=[],results={});start=time.time()
 L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];env=ROOT/'.local/qcp/env-exec.sh'
 def limits():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 def run(cmd,log,timeout=300):
  cmd=list(map(str,cmd));t=time.time()
  with pathlib.Path(log).open('w')as f:
   try:r=subprocess.run(cmd,cwd=rd,stdout=f,stderr=subprocess.STDOUT,timeout=timeout,preexec_fn=limits);rc=r.returncode
   except subprocess.TimeoutExpired:rc=124;f.write('\nexternal process timeout\n')
  st['commands'].append(dict(argv=cmd,rc=rc,seconds=time.time()-t,log=str(log)));return rc,pathlib.Path(log).read_text()
 def checked(cmd,log,timeout=300):
  rc,out=run(cmd,log,timeout);assert rc==0,(str(log),out[-1600:]);return out
 try:
  if models is None:
   md=rd/'models';m=build(md,jobs);assert m['passed'],m.get('error')
  else:
   md=pathlib.Path(models).resolve();assert json.loads((md/'status.json').read_text())['passed']
  st['models']=str(md)
  sd=rd/'strategy';nsd=rd/'neonstrategy';sd.mkdir();nsd.mkdir()
  maps=['-Q',str(md/'neon'),'NeonLib','-Q',str(md/'rvv'),'VektoRvv','-Q',str(md/'spec'),'C12','-Q',str(sd),'c12_arrays','-Q',str(nsd),'neon_array']
  strategies=[]
  for source,d,ns,proof in [(P/'proof/strategies/c12_arrays.strategies',sd,'c12_arrays',P/'proof/strategies/c12_arrays_strategy_proof.v'),(L/'neon/strategies/neon_array.strategies',nsd,'neon_array',L/'neon/strategies/neon_array_strategy_proof.v')]:
   checked([ROOT/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(source),'--coq-output-dir='+str(d),'--coq-logic-path='+ns],rd/(ns+'-generate.log'))
   names=re.findall(r'^Lemma (\S+) :',proof.read_text(),re.M)
   (d/proof.name).write_text(proof.read_text()+'\n'+'\n'.join('Print Assumptions '+n+'.' for n in names if 'Print Assumptions '+n+'.' not in proof.read_text())+'\n')
   checked([env]+flags+maps+[d/(ns+'_strategy_goal.v')],rd/(ns+'-goal.log'))
   out=checked([env]+flags+maps+[d/proof.name],rd/(ns+'-proof.log'))
   names=re.findall(r'^Lemma (\S+) :',proof.read_text(),re.M);audit(out,len(names));strategies.append((ns,proof.stem,names))
  kd=rd/'kernel';g=generate(kd);assert g['rc']==3,g.get('error')
  maps+=['-Q',str(kd),'C12Neon'];leaf=rd/'leaf';leaf.mkdir();maps+=['-Q',str(leaf),'NeonProof']
  for f in ['Types.v','flat_goal.v']:checked([env]+flags+maps+[kd/f],kd/(f+'.log'),600)
  text=(kd/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\S+) : (\S+)\.',text,re.M)
  catalog=json.loads((P/'proof/neon/proofs-by-name.json').read_text());assert set(n for n,t in fields)==set(catalog),(len(fields),len(catalog))
  header=text[:text.index('(*----- Function')]+'''\nFrom C12Neon Require Import Types flat_goal.
From C12 Require Import NeonBridge NeonPacket NeonPayload NeonPayload8 NeonEight NeonPayloadRaw NeonTail NeonSerialization.
Ltac gen_lists := repeat (match goal with
 | |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l);let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *;clear E
 | |- context [UShortArray.full _ _ ?l] => assert_fails (is_var l);let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *;clear E
 | |- context [UCharArray.full _ _ ?l] => assert_fails (is_var l);let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *;clear E end).
'''
  def one(ent):
   n,t=ent;p=leaf/(n+'.v');p.write_text(header+'\nLemma '+n+' : '+t+'.\nProof.\n'+catalog[n]['body']+'\nQed.\nPrint Assumptions '+n+'.\n')
   rc,out=run([env]+flags+maps+[p],leaf/(n+'.log'),300)
   if rc==0:audit(out,1)
   return n,rc
  with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:
   for n,rc in pool.map(one,fields):st['results'][n]=rc
  st['proved_fields']=sum(rc==0 for rc in st['results'].values());assert st['proved_fields']==len(fields),('unproved',len(fields)-st['proved_fields'])
  final=['From C12Neon Require Import flat_goal.']
  for ns,mod,names in strategies:final.append('Require '+ns+'.'+mod+'.')
  final+=['Require NeonProof.'+n+'.'for n,t in fields]+['Module Checked : C12Neon.flat_goal.VC_Correct.']
  for ns,mod,names in strategies:final.append('Include '+mod+'.')
  final+=['Definition '+n+' : '+t+' := NeonProof.'+n+'.'+n+'.'for n,t in fields]+['End Checked.']
  final+=['Print Assumptions Checked.'+n+'.'for n,t in fields]
  for ns,mod,names in strategies:final+=['Print Assumptions Checked.'+n+'.'for n in names]
  (rd/'Final.v').write_text('\n'.join(final)+'\n');out=checked([env]+flags+maps+[rd/'Final.v'],rd/'Final.log',600);audit(out,len(fields)+sum(len(x[2])for x in strategies))
  st.update(neon_functional_verified=True,VC_Correct=True,goal_sha256=hashlib.sha256((kd/'flat_goal.v').read_bytes()).hexdigest(),rc=3)
 except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr,flush=True)
 finally:st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--run-dir',required=True);a=ap.parse_args();sys.exit(verify(a.run_dir,a.jobs)['rc'])
