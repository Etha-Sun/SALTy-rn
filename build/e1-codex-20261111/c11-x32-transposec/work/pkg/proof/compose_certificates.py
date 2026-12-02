#!/usr/bin/env python3
"""Combine actual whole-body and public-caller certificates and recurse with coqchk."""
import argparse,hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path[:0]=[str(PKG/'proof/lib'),str(PKG/'proof/gen')]
from runtime import toolchain_root
import caller

def main():
 ap=argparse.ArgumentParser(description=__doc__);ap.add_argument('--jobs',required=True,type=int)
 for n in ['neon-proofs','neon-certificate','rvv-proofs','rvv-certificates','caller','neon-unit','rvv-generation','run-dir']:ap.add_argument('--'+n,required=True,type=Path)
 a=ap.parse_args();assert a.jobs==32
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True);(d/'Composition').mkdir()
 np=a.neon_proofs.resolve();nc=a.neon_certificate.resolve();rp=a.rvv_proofs.resolve();rc=a.rvv_certificates.resolve();cp=a.caller.resolve();models=rp/'512'
 out=dict(command=sys.argv,jobs=a.jobs,partial=True,proof_complete=False,scope='Joint kernel/caller VC closure under the common contract and pinned models; not an ISA or total-termination theorem',rc=1)
 def save():
  p=d/'status.tmp';p.write_text(json.dumps(out,indent=2)+'\n');p.replace(d/'status.json')
 def pins(s):
  for f,h in s['sha256'].items():assert hashlib.sha256(Path(f).read_bytes()).hexdigest()==h,f
 save()
 try:
  ns=json.loads((nc/'status.json').read_text());assert ns['rc']==3 and ns['neon_vc_correct'] and ns['fields']==387;pins(ns)
  for v in [128,256,512]:
   s=json.loads((rc/str(v)/'status.json').read_text());assert s['rc']==3 and s['rvv_vc_correct'] and s['fields']==441 and s['strategy_fields']==4 and s['vlen']==v;pins(s)
   goal=rp/str(v)/('Rvv'+str(v))/'rvv_goal.v';assert goal.read_bytes()==(a.rvv_generation/str(v)/'qcp/rvv_goal.v').read_bytes()
  cs=json.loads((cp/'status.json').read_text());assert cs['rc']==3 and len(cs['profiles'])==3
  for s in cs['profiles']:
   v=s['vlen'];assert s['rc']==3 and s['caller_vc_correct'] and s['exact_common_postcondition'];pins(s)
   for k,source,name in [('A',a.neon_unit,'test_neon'),('B',a.rvv_generation/str(v)/'rvv.c','xnn_x32_transposec_ukernel__8xv2_rvv')]:
    assert hashlib.sha256(caller.declaration(source,name).encode()).hexdigest()==s['declarations'][k]
  assert (cp/'Observation/Observation.v').read_bytes()==(PKG/'proof/coq/Observation.v').read_bytes()
  source='''From Coq Require Import ZArith List.
Import ListNotations.
From XtRvv Require Import NeonModel RvvState.
From TransposeObservation Require Import Observation.
From Certificate Require Import CheckedNeon.
'''
  for v in [128,256,512]:source+=f'From RvvCertificate{v} Require Import CheckedRvv{v}.\nFrom CallerCertificate{v} Require Import CheckedCaller.\n'
  source+='''Local Open Scope Z_scope.
Record E1Closure : Prop := {
 neon_body : Certificate.CheckedNeon.CompleteNeonCertificate;
'''
  for v in [128,256,512]:source+=f' rvv{v}_body : RvvCertificate{v}.CheckedRvv{v}.CompleteRvvCertificate;\n caller{v}_body : CallerCertificate{v}.CheckedCaller.CallerCertificate;\n'
  source+=''' common_result_idempotent : forall I old W H Si So,
   xt_result I (xt_result I old W H Si So) W H Si So=xt_result I old W H Si So;
 nonempty_call_domain : forall N,0<N ->
   xt_rdomain N 1 1 4 4 4096 8192 (fun x=>Z.min N x) [17;34] [None]
}.
Definition checked_equivalence : E1Closure := {|
 neon_body := Certificate.CheckedNeon.checked_neon;
'''
  for v in [128,256,512]:source+=f' rvv{v}_body := RvvCertificate{v}.CheckedRvv{v}.checked_rvv;\n caller{v}_body := CallerCertificate{v}.CheckedCaller.checked_caller;\n'
  source+=''' common_result_idempotent := Observation.result_idempotent;
 nonempty_call_domain := Observation.concrete_call_witness
|}.
Print Assumptions checked_equivalence.
'''
  f=d/'Composition/Complete.v';f.write_text(source)
  root=toolchain_root();flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
  for n in ['NeonLib','XtRvv','VektoRvv','ArrayStrategies']:flags+=['-Q',str(models/n),n]
  flags+=['-Q',str(np/'Neon'),'Neon','-Q',str(np/'Vc'),'Vc','-Q',str(nc/'Certificate'),'Certificate']
  for v in [128,256,512]:
   flags+=['-Q',str(rp/str(v)/('Rvv'+str(v))),'Rvv'+str(v),'-Q',str(rp/str(v)/'Vc'),'RvvVc'+str(v),'-Q',str(rc/str(v)/'Certificate'),'RvvCertificate'+str(v),'-Q',str(cp/str(v)/'goals'),'Public'+str(v),'-Q',str(cp/str(v)/'Certificate'),'CallerCertificate'+str(v)]
  flags+=['-Q',str(cp/'Observation'),'TransposeObservation','-Q',str(d/'Composition'),'TransposeE1']
  env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
  cmd=['prlimit','--as=34359738368','--','timeout','--kill-after=5','1200',*flags,str(f)];out['compile_command']=cmd;save();t=time.monotonic();r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True);log=r.stdout+r.stderr;(d/'compile.log').write_text(log);out.update(coqc_rc=r.returncode,coqc_seconds=round(time.monotonic()-t,3));assert r.returncode==0,log[-1600:]
  allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()};resolved={};assert 'addr_of_arrow_field_inv' not in log
  for n in set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',log,re.M))-{'Axioms'}:
   found={x for x in allowed if x==n or x.endswith('.'+n)};assert len(found)==1,(n,found);resolved[n]=found.pop()
  out['assumptions']=resolved
  cmd=['prlimit','--as=34359738368','--','timeout','--kill-after=5','3600',str(root/'.local/qcp/coq-8.20.1/bin/coqchk'),'-silent','-m',*flags[3:],'TransposeE1.Complete'];out['coqchk_command']=cmd;save();t=time.monotonic()
  with (d/'coqchk.log').open('w') as log:r=subprocess.run(cmd,cwd=d,env=env,stdout=log,stderr=subprocess.STDOUT)
  out.update(coqchk_rc=r.returncode,coqchk_seconds=round(time.monotonic()-t,3));assert r.returncode==0,'Joint recursive coqchk failed'
  out.update(rc=3,joint_recursive_check=True,equivalence_certificate=True,neon_fields=387,rvv_fields={str(v):441 for v in [128,256,512]},caller_fields={str(s['vlen']):s['fields'] for s in cs['profiles']},sha256={str(f):hashlib.sha256(f.read_bytes()).hexdigest(),str(f.with_suffix('.vo')):hashlib.sha256(f.with_suffix('.vo').read_bytes()).hexdigest()})
 except Exception as e:out['error']=str(e)
 save();print(json.dumps({k:out.get(k) for k in ['rc','equivalence_certificate','joint_recursive_check','error']}));return out['rc']
if __name__=='__main__':raise SystemExit(main())
