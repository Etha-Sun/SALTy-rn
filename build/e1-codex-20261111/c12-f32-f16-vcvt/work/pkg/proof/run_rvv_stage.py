#!/usr/bin/env python3
"""Rebuild all actual RVV VC_Correct certificates; pair-level result remains partial until NEON and bridge are certified."""
import argparse,pathlib,sys,json,subprocess,concurrent.futures,resource,shutil,time,re,hashlib
from build_models import build
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def verify(rd,jobs=32,models=None):
 rd=pathlib.Path(rd).resolve();assert jobs==32;assert not rd.exists() or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
 st=dict(scope='Original Bopt complete RVV functional proofs, three VLEN profiles',argv=[sys.executable]+sys.argv,jobs=jobs,partial=True,whole_pair_verified=False,rvv_functional_verified=False,rc=1,commands=[],profiles={});start=time.time();L=pathlib.Path(json.loads((P/'ledger.json').read_text())['library']['path']);env=ROOT/'.local/qcp/env-exec.sh';flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 allow={s.split('#')[0].strip().split()[0] for s in (ROOT/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if s.split('#')[0].strip()}
 def limits():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 def run(cmd,log,timeout=300):
  t=time.time()
  try:r=subprocess.run(list(map(str,cmd)),cwd=rd,capture_output=True,text=True,timeout=timeout,preexec_fn=limits);rc=r.returncode;out=r.stdout;err=r.stderr
  except subprocess.TimeoutExpired as e:rc=124;out=(e.stdout or b'').decode() if isinstance(e.stdout,bytes) else e.stdout or '';err='external process timeout'
  pathlib.Path(log).write_text(out+err);st['commands'].append(dict(argv=list(map(str,cmd)),rc=rc,seconds=time.time()-t,log=str(log)));assert rc==0,(str(log),err[-1500:]);return out
 def audit(out,expected):
  from assumptions import audit as strict_audit
  canonical=set(strict_audit(out,expected))
  st['assumptions']=sorted(set(st.get('assumptions',[]))|canonical)

 try:
  if models is None:
   md=rd/'models';b=build(md,jobs);assert b['passed'],b.get('error')
  else:
   md=pathlib.Path(models).resolve();assert json.loads((md/'status.json').read_text())['passed']
  st['models']=str(md);sd=rd/'strategy';sd.mkdir()
  base=['-Q',str(md/'neon'),'NeonLib','-Q',str(md/'rvv'),'VektoRvv','-Q',str(md/'spec'),'C12','-Q',str(sd),'c12_arrays']
  run([ROOT/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/strategies/c12_arrays.strategies'),'--coq-output-dir='+str(sd),'--coq-logic-path=c12_arrays'],rd/'strategy-generate.log')
  shutil.copy2(P/'proof/strategies/c12_arrays_strategy_proof.v',sd/'c12_arrays_strategy_proof.v')
  for f in ['c12_arrays_strategy_goal.v','c12_arrays_strategy_proof.v']:
   out=run([env]+flags+base+[sd/f],rd/(f+'.log'))
   if 'proof' in f:audit(out,8)
  proofs=json.loads((P/'proof/rvv/proofs.json').read_text())
  for vlen in [128,256,512]:
   d=rd/str(vlen);d.mkdir();ns='C12Rvv'+str(vlen);ps='RVVProof'+str(vlen);leaf=d/'leaf';leaf.mkdir();maps=base+['-Q',str(d),ns,'-Q',str(leaf),ps]
   run([sys.executable,P/'proof/gen_rvv_kernel.py','--vlen',vlen,'--out-dir',d],d/'generate.log')
   run([env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(d/'flat.c'),'--coq-output-dir='+str(d),'--coq-logic-path='+ns,'-slp',P/'proof/strategies','c12_arrays'],d/'qcp.log',900)
   for f in ['Types.v','flat_goal.v']:run([env]+flags+maps+[d/f],d/(f+'.log'),600)
   text=(d/'flat_goal.v').read_text();fields=re.findall(r'^Axiom (proof_of_\S+) : (\S+)\.',text,re.M);assert set(n for n,t in fields)==set(proofs)
   header=text[:text.index('(*----- Function')]+'\nFrom '+ns+' Require Import Types flat_goal.\nFrom C12 Require Import KernelFacts Packet PacketBridge.\n'
   header+='''
Ltac gen_lists := repeat (match goal with
 | |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro
 | |- context [UShortArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro
 | |- context [UCharArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro end).
'''
   def one(entry):
    n,t=entry;p=leaf/(n+'.v');p.write_text(header+'\nLemma '+n+' : '+t+'.\nProof.\n'+proofs[n]['body']+'\nQed.\nPrint Assumptions '+n+'.\n');out=run([env]+flags+maps+[p],leaf/(n+'.log'),300);audit(out,1);return n
   def attempt(entry):
    try:return {'name':one(entry),'rc':0}
    except Exception as e:return {'name':entry[0],'rc':1,'error':repr(e)}
   with concurrent.futures.ThreadPoolExecutor(max_workers=jobs)as pool:completed=list(pool.map(attempt,fields))
   st['profiles'][str(vlen)]={'results':completed}
   assert all(r['rc']==0 for r in completed),[r for r in completed if r['rc']]
   final=['From '+ns+' Require Import flat_goal.','Require c12_arrays.c12_arrays_strategy_proof.']+['Require '+ps+'.'+n+'.'for n,t in fields]+['Module Checked : '+ns+'.flat_goal.VC_Correct.','Include c12_arrays_strategy_proof.']
   final+=['Definition '+n+' : '+t+' := '+ps+'.'+n+'.'+n+'.' for n,t in fields];final+=['End Checked.']+['Print Assumptions Checked.'+n+'.'for n,t in fields]+['Print Assumptions Checked.c12_arrays_strategy'+str(i)+'_correctness.'for i in range(1,9)]
   (d/'Final.v').write_text('\n'.join(final)+'\n');out=run([env]+flags+maps+[d/'Final.v'],d/'Final.log',600);audit(out,len(fields)+8)
   st['profiles'][str(vlen)]={'proved_fields':len(fields),'VC_Correct':True,'assumptions_audited':True,'goal_sha256':hashlib.sha256((d/'flat_goal.v').read_bytes()).hexdigest()};print('RVV VLEN',vlen,'VC_Correct checked',flush=True)
  st.update(rvv_functional_verified=True,rc=3)
 except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr)
 finally:st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st
if __name__=='__main__':
 a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--jobs',type=int,default=32);x=a.parse_args();sys.exit(verify(x.run_dir,x.jobs)['rc'])
