#!/usr/bin/env python3
"""Check the original 387-field NEON VC_Correct and its combined assumptions.
This closes only NEON; the E1 package remains partial until all RVV sides close.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',required=True,type=int)
 ap.add_argument('--proofs',required=True,type=Path)
 ap.add_argument('--run-dir',required=True,type=Path)
 a=ap.parse_args();assert a.jobs==32
 p=a.proofs.resolve();d=a.run_dir.resolve()
 assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 (d/'Certificate').mkdir()
 status=json.loads((p/'status.json').read_text())
 raw=(p/'Neon/neon_goal.v').read_text()
 fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',raw)
 assert len(fields)==387 and all(x==y for x,y in fields)
 kernel=[x for x,y in fields if x.startswith('test_neon_')]
 helpers=[x for x,y in fields if not x.startswith('test_neon_')]
 assert len(kernel)==374 and len(helpers)==13
 assert set(status['selected_fields'])==set(kernel)
 assert all(x['rc']==0 for x in status['dependencies'])
 ok={x['name'] for x in status['proofs'] if x['rc']==0}
 assert ok==set(kernel),(set(kernel)-ok)
 src='''From Coq Require Import ZArith List Lia String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel HelperFacts.
From Neon Require Import neon_goal.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Local Open Scope sac.
'''
 for n in kernel:
  assert (p/f'Vc/{n}.vo').is_file()
  src+=f'From Vc Require Import {n}.\n'
 src+='Module CheckedNeon : neon_goal.VC_Correct.\n'
 for n in helpers:
  src+=f'Lemma proof_of_{n} : neon_goal.{n}.\nProof.\n  unfold neon_goal.{n}.\n'
  if n=='round_down_po2_partial_solve_wit_2':
   src+='  intros _. unfold neon_goal.round_down_po2_partial_solve_wit_2_aux.\n'
  elif re.search(r'\)\s*\\/\s*\(',raw[raw.index('Definition '+n+' :='):].split('\n.')[0]):
   src+='  left.\n'
  src+='''  intros; subst.
  unfold xt_doz, xt_ispo2, xt_rd in *.
  repeat match goal with
  | |- context [Z.ltb ?a ?b] => destruct (Z.ltb_spec a b)
  | |- context [Z.eqb ?a ?b] => destruct (Z.eqb_spec a b)
  end;
  try rewrite xt_land_neg2;
  entailer!.
Qed.
'''
 for n in kernel:src+=f'Definition proof_of_{n} : neon_goal.{n} := {n}.proof.\n'
 src+='End CheckedNeon.\nRecord CompleteNeonCertificate : Prop := {\n'
 src+=';\n'.join(f' checked_{n} : neon_goal.{n}' for n,y in fields)+'\n}.\n'
 src+='Definition checked_neon : CompleteNeonCertificate := {|\n'
 src+=';\n'.join(f' checked_{n} := CheckedNeon.proof_of_{n}' for n,y in fields)+'\n|}.\nPrint Assumptions checked_neon.\n'
 v=d/'Certificate/CheckedNeon.v';v.write_text(src)
 root=toolchain_root();flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags']
 flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','Neon','Vc']:flags+=['-Q',str(p/n),n]
 flags+=['-Q',str(d/'Certificate'),'Certificate']
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env.get('PATH','')
 cmd=['prlimit','--as=17179869184','--','timeout','1200',*flags,str(v)]
 s=dict(command=sys.argv,jobs=a.jobs,compile_command=cmd,scope='All 387 original NEON VC_Correct fields; RVV and full E1 gate pending',fields=387,partial=True,rc=1)
 (d/'status.json').write_text(json.dumps(s,indent=2)+'\n');t=time.monotonic()
 r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True)
 out=r.stdout+r.stderr;(d/'compile.log').write_text(out)
 s.update(coqc_rc=r.returncode,seconds=round(time.monotonic()-t,3))
 if r.returncode==0:
  assert 'addr_of_arrow_field_inv' not in out
  allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
  names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',out,re.M))-{'Axioms'}
  resolved={}
  for n in names:
   matches={x for x in allowed if x==n or x.endswith('.'+n)};assert len(matches)==1,(n,matches);resolved[n]=matches.pop()
  s.update(rc=3,neon_vc_correct=True,assumptions=resolved)
 s['sha256']={str(q):hashlib.sha256(q.read_bytes()).hexdigest() for q in [v,p/'Neon/neon_goal.v',p/'status.json',*[q for q in p.rglob('*.v')]]}
 (d/'status.json').write_text(json.dumps(s,indent=2)+'\n');print(json.dumps({k:s[k] for k in ['rc','fields','scope','partial']}));return s['rc']
if __name__=='__main__':raise SystemExit(main())
