#!/usr/bin/env python3
"""Checked proofs for the package's array and address strategies (development)."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import re
import resource
import subprocess
import sys
import time
PKG=Path(__file__).resolve().parents[1];REPO=Path('/srv/home/yuechunsun/tools/lean');ENV=REPO/'.local/qcp/env-exec.sh'
def limit():resource.setrlimit(resource.RLIMIT_AS,(16*1024**3,16*1024**3))
def main():
 p=argparse.ArgumentParser();p.add_argument('--strategies',type=Path,required=True);p.add_argument('--out-dir',type=Path,required=True)
 p.add_argument('--namespace',required=True);p.add_argument('--jobs',type=int,default=32)
 a=p.parse_args();rd=a.out_dir.resolve();rd.mkdir(parents=True,exist_ok=True);ns=a.namespace
 flags=json.loads((REPO/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];maps=['-Q',str(rd),ns]
 status={'argv':[sys.executable]+sys.argv,'jobs':a.jobs,'commands':[],'results':[],'passed':False,'rc':1}
 def run(cmd,name):
  start=time.time();r=subprocess.run(list(map(str,cmd)),cwd=rd,capture_output=True,text=True,timeout=180,preexec_fn=limit)
  (rd/(name+'.log')).write_text(r.stdout+r.stderr);status['commands'].append({'argv':list(map(str,cmd)),'rc':r.returncode,'seconds':time.time()-start});return r.returncode
 def compile(f):return run([ENV]+flags+maps+[f],Path(f).stem)
 rc=1
 try:
  assert run([ENV,'StrategyCheck','--arch=64','--endian=little','--no-exec-info','--input-file='+str(a.strategies.resolve()),'--coq-output-dir='+str(rd),'--coq-logic-path='+ns],'generation')==0
  goal=rd/'c13_strategy_goal.v';assert compile(goal)==0
  raw=goal.read_text();head=raw[:raw.index('Definition c13_strategy')]+f'Require Import {ns}.c13_strategy_goal.\n'
  rules=re.split(r'(?=^id :)',a.strategies.read_text(),flags=re.M)[1:]
  def one(rule):
   num=int(re.search(r'id : (\d+)',rule)[1]);arr=re.search(r'(UCharArray|UShortArray|UIntArray)',rule)[1]
   tac='pre_process_default. subst. cancel.'
   if num<=6:
    if num in (1,4):
     tac='pre_process_default. subst. replace (p+0*sizeof(UCHAR)) with p by ring. cancel.'
    else:
     tac='pre_process_default. subst. replace (p+(j+k)*sizeof(UCHAR)) with (p+j*sizeof(UCHAR)+k*sizeof(UCHAR)) by ring. cancel.'
   elif '::full(?p, ?n, ?l)' in rule and '::undef_full(?p, ?n)' in rule:
    tac=f'pre_process_default. sep_apply {arr}.full_to_undef_full. entailer!.'
   elif 'right_add(l == r)' in rule:
    tac='pre_process_default. Intros_p H1. subst. cancel.'
   elif 'right_add(l == nil' in rule:
    tac=f'pre_process_default. Intros_p H1. subst. rewrite {arr}.full_empty. entailer!.'
   elif 'right :' in rule and 'infer(n == 0)' in rule:
    tac=f'pre_process_default. subst n. rewrite {arr}.undef_full_empty. entailer!.'
   elif 'left :' in rule and 'infer(n == 0)' in rule and '::full(' in rule:
    tac=f'''pre_process_default. subst n.
       prop_apply ({arr}.full_Zlength p 0 l). Intros.
       assert (l=nil) by (destruct l; [reflexivity | simpl in H; rewrite Zlength_cons in H; pose proof (Zlength_nonneg l); lia]).
       subst l. rewrite {arr}.full_empty. entailer!.'''
   elif 'left :' in rule and 'infer(n == 0)' in rule:
    tac=f'pre_process_default. subst n. rewrite {arr}.undef_full_empty. entailer!.'
   elif 'left_add(UCharArray::undef_full' in rule:
    tac='''pre_process_default. subst q.
      sep_apply_l_atomic (UCharArray.undef_full_split_to_undef_full p m n).
      - dump_pre_spatial. lia.
      - cancel. apply_sepcon_adjoint. entailer!.'''
   elif 'app{Z}' in rule:
    tac='''pre_process_default. subst q. replace n2 with (n-n1) by lia.
      sep_apply_l_atomic (UCharArray.full_merge_to_full p n1 n l1 l2).
      - dump_pre_spatial. lia.
      - cancel. Intros_r l. apply_sepcon_adjoint. entailer!.'''
   f=rd/f's{num:03d}.v';name=f'c13_strategy{num}'
   f.write_text(head+f'Lemma proved : {name}.\nProof. unfold {name}. {tac}\nQed.\n')
   return {'id':num,'rc':compile(f),'file':f.name}
  with ThreadPoolExecutor(max_workers=a.jobs) as pool:status['results']=list(pool.map(one,rules))
  if all(x['rc']==0 for x in status['results']):
   t=f'Require Import {ns}.c13_strategy_goal.\n'
   for row in status['results']: t+=f'Require {ns}.s{row["id"]:03d}.\n'
   for row in status['results']:
    num=row['id'];t+=f'Definition c13_strategy{num}_correctness : c13_strategy{num} := {ns}.s{num:03d}.proved.\n'
   t+='Module Checked : c13_Strategy_Correct.\n'
   for row in status['results']:
    num=row['id'];t+=f'Definition c13_strategy{num}_correctness : c13_strategy{num} := {ns}.s{num:03d}.proved.\n'
   t+='End Checked.\n'
   for row in status['results']:t+=f'Print Assumptions c13_strategy{row["id"]}_correctness.\n'
   f=rd/'c13_strategy_proof.v';f.write_text(t);assert compile(f)==0
   allow={l.split('#')[0].strip().split()[0] for l in (REPO/'build/e2e3-workers-20261106/assumptions-allowlist.STANDARD.txt').read_text().splitlines() if l.split('#')[0].strip()}
   log=(rd/'c13_strategy_proof.log').read_text();seen=set(re.findall(r'^(\S+)\s*:',log,re.M))-{'Axioms'}
   assert seen<=allow,'unapproved assumptions '+str(seen-allow)
   assert log.count('Axioms:')+log.count('Closed under the global context')==len(status['results'])
   status['assumptions_checked']=True;status['passed']=True;rc=0
  else:rc=3
 except Exception as e:status['error']=str(e)
 finally:
  status['rc']=rc;(rd/'status.json').write_text(json.dumps(status,indent=2)+'\n')
  print('strategies',len(status['results']),'compiled',sum(x['rc']==0 for x in status['results']),'rc',rc)
 return rc
if __name__=='__main__':sys.exit(main())
