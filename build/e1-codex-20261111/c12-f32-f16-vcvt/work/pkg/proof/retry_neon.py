#!/usr/bin/env python3
"""Retry only failed VC fields against an immutable development dependency closure."""
import pathlib,json,subprocess,concurrent.futures,resource,re,sys,time,argparse
P=pathlib.Path(__file__).resolve().parents[1];ROOT=__import__("environment").ROOT
def main():
 ap=argparse.ArgumentParser();ap.add_argument('--prior',required=True);ap.add_argument('--run-dir',required=True);ap.add_argument('--jobs',type=int,default=32);a=ap.parse_args();assert a.jobs==32
 old=pathlib.Path(a.prior).resolve();rd=pathlib.Path(a.run_dir).resolve();assert not rd.exists() or not any(rd.iterdir());rd.mkdir(parents=True,exist_ok=True)
 status=json.loads((old/'status.json').read_text());fields=[(n,n[len('proof_of_'):]) for n,r in status['results'].items() if r!=0];text=(old/'kernel/flat_goal.v').read_text()
 flags=json.loads((ROOT/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];maps=['-Q',str(old/'neon'),'NeonLib','-Q',str(old/'rvv'),'VektoRvv','-Q',str(old/'spec'),'C12','-Q',str(old/'strategy'),'c12_arrays','-Q',str(old/'kernel'),'C12Neon','-Q',str(rd),'C12Retry','-Q',str(old/'neonstrategy'),'neon_array']
 header=text[:text.index('(*----- Function')].replace('Local Open Scope sac.','From C12Neon Require Import Types flat_goal.\nLocal Open Scope sac.')
 header+='''
Ltac gen_lists := repeat (match goal with
 | |- context [UIntArray.full _ _ ?l] => assert_fails (is_var l); let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *; clear E
 | |- context [UShortArray.full _ _ ?l] => assert_fails (is_var l); let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *; clear E
 | |- context [UCharArray.full _ _ ?l] => assert_fails (is_var l); let v:=fresh "LV" in let E:=fresh "EV" in remember l as v eqn:E in *; clear E end).
'''
 def lim():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,32*1024**3))
 results={};commands=[];start=time.time()
 def one(entry):
  name,typ=entry;body=re.search(r'^Definition '+re.escape(typ)+r' :=(.*?)(?=^Definition |^Module Type)',text,re.S|re.M).group(1);path=rd/(name+'.v')
  if 'which_implies' in name:
   tac='intros; unfold UndefStructPredfloat32x4_t, UndefStructPreduint32x4_t, UndefStructPreduint32x2_t, UndefStructPreduint16x8_t, UndefStructPreduint16x4_t; csimpl; entailer!; try lia.'
  elif typ+'_aux' in body:
   tac='intros _; unfold '+typ+'_aux; intros; gen_lists; csimpl; entailer!; try lia.'
  else:tac=('right; ' if '\\/' in body else '')+'intros; gen_lists; csimpl; entailer!; try (rewrite ?sizeof_float, ?sizeof_ushort in *; lia).'
  path.write_text(header+'\nLemma '+name+' : '+typ+'.\nProof. unfold '+typ+'; '+tac+' all: try apply UIntArray.full_to_undef_full. all: try apply UShortArray.full_to_undef_full. all: try apply UCharArray.full_to_undef_full. Qed.\nPrint Assumptions '+name+'.\n')
  cmd=[str(ROOT/'.local/qcp/env-exec.sh')]+flags+maps+[str(path)];t=time.time()
  try:r=subprocess.run(cmd,cwd=rd,capture_output=True,text=True,timeout=180,preexec_fn=lim);rc=r.returncode;log=r.stdout+r.stderr
  except subprocess.TimeoutExpired:rc=124;log='coqc process timeout 180s'
  (rd/(name+'.log')).write_text(log);return name,rc,dict(argv=cmd,rc=rc,seconds=time.time()-t)
 with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs) as pool:
  for n,r,c in pool.map(one,fields):results[n]=r;commands.append(c)
 st=dict(argv=[sys.executable]+sys.argv,jobs=32,partial=True,whole_kernel_verified=False,rc=3,prior=str(old),results=results,proved=sum(r==0 for r in results.values()),commands=commands,seconds=time.time()-start)
 (rd/'status.json').write_text(json.dumps(st,indent=2)+'\n');print('retry proved',st['proved'],'of',len(fields));return 3
if __name__=='__main__':sys.exit(main())
