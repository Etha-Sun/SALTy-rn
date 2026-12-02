#!/usr/bin/env python3
"""Bounded development run. Never grants a complete kernel result by compiling placeholders."""
import pathlib,sys,json,subprocess,resource,concurrent.futures,re,shutil,time,argparse
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--run-dir',required=True);ap.add_argument('--jobs',type=int,default=32);ap.add_argument('--vlen',type=int,default=128);a=ap.parse_args();assert a.jobs==32
 rd=pathlib.Path(a.run_dir).resolve();assert not rd.exists() or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
 ledger=json.loads((P/'ledger.json').read_text());L=pathlib.Path(ledger['library']['path']);records=[];start=time.time()
 st={'scope':'NEON whole-function development','argv':[sys.executable]+sys.argv,'jobs':a.jobs,'partial':True,'whole_kernel_verified':False,'commands':records,'rc':1}
 def lim():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 def run(cmd,name,timeout=180):
  t=time.time();r=subprocess.run(list(map(str,cmd)),cwd=rd,capture_output=True,text=True,timeout=timeout,preexec_fn=lim);(rd/(name+'.log')).write_text(r.stdout+r.stderr);records.append({'argv':list(map(str,cmd)),'rc':r.returncode,'seconds':time.time()-t,'log':name+'.log'});return r
 flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];env=ROOT/'.local/qcp/env-exec.sh'
 for n in ['neon','rvv','spec','strategy','kernel','vcs','neonstrategy']: (rd/n).mkdir()
 maps=['-Q',str(rd/'neon'),'NeonLib','-Q',str(rd/'rvv'),'VektoRvv','-Q',str(rd/'spec'),'C12','-Q',str(rd/'strategy'),'c12_arrays','-Q',str(rd/'kernel'),'C12Neon','-Q',str(rd/'vcs'),'C12VC','-Q',str(rd/'neonstrategy'),'neon_array']
 def cc(path):return run([env]+flags+maps+[path],path.stem,180)
 try:
  for isa,f in [('neon','NeonLib.v'),('rvv','RvvModel.v')]:shutil.copy2(L/isa/f,rd/isa/f)
  with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
   for r in pool.map(cc,[rd/'neon/NeonLib.v',rd/'rvv/RvvModel.v']):assert r.returncode==0,r.stderr[-1500:]
  for f in ['BlockModels.v','KernelModel.v']:
   shutil.copy2(P/'spec'/f,rd/'spec'/f);r=cc(rd/'spec'/f);assert r.returncode==0,r.stderr[-1500:]
  r=run([ROOT/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(P/'proof/strategies/c12_arrays.strategies'),'--coq-output-dir='+str(rd/'strategy'),'--coq-logic-path=c12_arrays'],'strategy',180);assert r.returncode==0,r.stderr[-1500:]
  shutil.copy2(P/'proof/strategies/c12_arrays_strategy_proof.v',rd/'strategy/c12_arrays_strategy_proof.v')
  text=(rd/'strategy/c12_arrays_strategy_proof.v').read_text().replace('From C12Arrays','From c12_arrays');(rd/'strategy/c12_arrays_strategy_proof.v').write_text(text)
  for f in ['c12_arrays_strategy_goal.v','c12_arrays_strategy_proof.v']:
   r=cc(rd/'strategy'/f);assert r.returncode==0,r.stderr[-1500:]
  shutil.copy2(L/'neon/NeonLibFacts.v',rd/'neon/NeonLibFacts.v')
  r=cc(rd/'neon/NeonLibFacts.v');assert r.returncode==0,r.stderr[-1500:]
  r=run([ROOT/'.local/qcp/QCP-V2.1.4/linux-binary/StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(L/'neon/strategies/neon_array.strategies'),'--coq-output-dir='+str(rd/'neonstrategy'),'--coq-logic-path=neon_array'],'neon-strategy',180);assert r.returncode==0,r.stderr[-1500:]
  shutil.copy2(L/'neon/strategies/neon_array_strategy_proof.v',rd/'neonstrategy/neon_array_strategy_proof.v')
  for f in ['neon_array_strategy_goal.v','neon_array_strategy_proof.v']:
   r=cc(rd/'neonstrategy'/f);assert r.returncode==0,r.stderr[-1500:]
  r=run([sys.executable,P/'proof/gen_neon_kernel.py','--out-dir',rd/'kernel'],'generate-unit');assert r.returncode==0,r.stderr[-1500:]
  r=run([env,'qcp','--arch=64','--endian=little','--no-float-finite-vc','--no-exec-info','--input-file='+str(rd/'kernel/flat.c'),'--coq-output-dir='+str(rd/'kernel'),'--coq-logic-path=C12Rvv'+str(a.vlen),'-slp',P/'proof/strategies','c12_arrays','-slp',L/'neon/strategies','neon_array'],'qcp',900);assert r.returncode==0,r.stderr[-1500:]
  for f in ['Types.v','flat_goal.v']:
   r=cc(rd/'kernel'/f);assert r.returncode==0,r.stderr[-1500:]
  text=(rd/'kernel/flat_goal.v').read_text();ns='C12Neon'
  fields=re.findall(r'^Axiom (proof_of_\S+) : (\S+)\.',text,re.M)
  header=text[:text.index('(*----- Function')].replace('Local Open Scope sac.','From '+ns+' Require Import Types flat_goal.\nLocal Open Scope sac.')
  header+='''
Ltac gen_lists := repeat (match goal with
 | |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro
 | |- context [UShortArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro
 | |- context [UCharArray.full _ _ ?l] => assert_fails (is_var l); generalize l; intro end).
'''
  results={}
  def prove(entry):
   name,typ=entry;path=rd/'vcs'/(name+'.v')
   if 'which_implies' in typ:
    tactic='intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t, UndefStructPreduint32x2_t, UndefStructPreduint16x8_t, UndefStructPreduint16x4_t; csimpl; entailer!; try lia.'
   else:
    body=re.search(r'^Definition '+re.escape(typ)+r' :=(.*?)(?=^Definition |^Module Type)',text,re.S|re.M).group(1)
    tactic=('intros _; unfold '+typ+'_aux; ' if typ+'_aux' in body else ('right; ' if r'\/' in body else ''))+'intros; gen_lists; csimpl; entailer!; try apply UIntArray.full_to_undef_full; try apply UShortArray.full_to_undef_full; try (rewrite ?sizeof_float, ?sizeof_ushort, ?sizeof_uchar in *; lia).'

   path.write_text(header+'\nLemma '+name+' : '+typ+'.\nProof. unfold '+typ+'; '+tactic+' Qed.\nPrint Assumptions '+name+'.\n')
   try:r=cc(path);return name,r.returncode
   except subprocess.TimeoutExpired:return name,124
  with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
   for name,rc in pool.map(prove,fields):results[name]=rc
  st.update(generated_fields=len(fields),proved=sum(rc==0 for rc in results.values()),results=results)
  st['rc']=3;print('QCP generated',len(fields),'fields; development proofs passed',st['proved'])
 except Exception as e:st['error']=repr(e);print(repr(e),file=sys.stderr)
 finally:st['seconds']=time.time()-start;(rd/'status.json').write_text(json.dumps(st,indent=2)+'\n')
 return st['rc']
if __name__=='__main__':sys.exit(main())
