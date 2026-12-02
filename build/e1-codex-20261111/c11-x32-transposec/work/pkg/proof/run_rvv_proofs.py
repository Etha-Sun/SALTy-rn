#!/usr/bin/env python3
"""Replay selected actual RVV VC fields; missing fields always remain partial."""
import argparse,hashlib,json,os,re,shutil,subprocess,sys,time
from concurrent.futures import ThreadPoolExecutor,as_completed
from pathlib import Path
PKG=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(PKG/'proof/lib'))
from runtime import toolchain_root

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 ap.add_argument('--jobs',type=int,required=True);ap.add_argument('--run-dir',type=Path,required=True)
 ap.add_argument('--goals',type=Path,required=True);ap.add_argument('--vlen',type=int,choices=[128,256,512],required=True)
 ap.add_argument('--common-deps',type=Path,help='Reuse checked model objects from an earlier stage of the same replay')
 ap.add_argument('--coqc-timeout',type=int,default=120);ap.add_argument('--select',default='');ap.add_argument('--limit',type=int)
 a=ap.parse_args();assert a.jobs==32 and 0<a.coqc_timeout<=3600
 d=a.run_dir.resolve();assert not d.exists() or not any(d.iterdir());d.mkdir(parents=True,exist_ok=True)
 g=a.goals.resolve();ns='Rvv'+str(a.vlen);root=toolchain_root()
 for n in ['NeonLib','XtRvv','VektoRvv','ArrayStrategies',ns,'Vc','ProofSources']:(d/n).mkdir()
 for p in (PKG/'proof/coq/XtRvv').glob('*.v'):shutil.copyfile(p,d/'XtRvv'/p.name)
 for p in (PKG/'proof/rvv-proofs').glob('*.vpart'):shutil.copyfile(p,d/'ProofSources'/p.name)
 shutil.copyfile(PKG/'contracts/unified/neon/NeonLib.v',d/'NeonLib/NeonLib.v')
 shutil.copyfile(PKG/'contracts/unified/rvv/RvvModel.v',d/'VektoRvv/RvvModel.v')
 shutil.copyfile(g/'rvv_goal.v',d/ns/'rvv_goal.v')
 shutil.copyfile(g.parent/f'RvvProfile{a.vlen}.v',d/f'XtRvv/RvvProfile{a.vlen}.v')
 for name in ['arrays_strategy_goal.v','arrays_strategy_proof.v']:
  shutil.copyfile(g.parent.parent/'strategies'/name,d/'ArrayStrategies'/name)
 flags=json.loads((root/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];flags[0]=str(root/'.local/qcp/runtime/bin/qcp-env')
 for n in ['NeonLib','XtRvv','VektoRvv','ArrayStrategies',ns]:flags+=['-Q',str(d/n),n]
 vc_namespace='RvvVc'+str(a.vlen)
 flags+=['-Q',str(d/'Vc'),vc_namespace]
 env=os.environ.copy();env['PATH']=str(root/'.local/qcp/coq-8.20.1/bin')+':'+env['PATH']
 status=dict(command=sys.argv,vc_namespace=vc_namespace,vlen=a.vlen,jobs=a.jobs,partial=True,proof_complete=False,scope='Selected actual RVV fields; no kernel closure',rc=1,dependencies=[],proofs=[],goal_sha256=hashlib.sha256((g/'rvv_goal.v').read_bytes()).hexdigest())
 def save():(d/'status.json').write_text(json.dumps(status,indent=2)+'\n')
 def compile(p,seconds):
  cmd=['prlimit','--as=17179869184','--','timeout','--kill-after=5',str(seconds),*flags,str(p)];t=time.monotonic()
  r=subprocess.run(cmd,cwd=d,env=env,capture_output=True,text=True);out=r.stdout+r.stderr;(d/(p.stem+'.log')).write_text(out)
  result=dict(name=p.stem,source_sha256=hashlib.sha256(p.read_bytes()).hexdigest(),command=cmd,rc=r.returncode,seconds=round(time.monotonic()-t,3))
  if not r.returncode:
   allowed={l.split('#')[0].strip() for l in (PKG/'proof/assumptions-allowlist.txt').read_text().splitlines() if l.split('#')[0].strip()}
   names=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',out,re.M))-{'Axioms'};resolved={}
   for n in names:
    found={x for x in allowed if x==n or x.endswith('.'+n)}
    if len(found)!=1:result.update(rc=1,error='Assumption outside allowlist: '+n);break
    resolved[n]=found.pop()
   result['assumptions']=resolved
   if 'addr_of_arrow_field_inv' in out:result.update(rc=1,error='Forbidden assumption')
  return result
 reused={}
 common_dirs=['NeonLib','XtRvv','VektoRvv','ArrayStrategies']
 if a.common_deps:
  common=a.common_deps.resolve();cs=json.loads((common/'status.json').read_text())
  assert cs.get('dependencies') and all(x['rc']==0 for x in cs['dependencies'])
  objects=dict(cs.get('model_objects',{}))
  for record in cs['dependencies']:
   source=Path(record['command'][-1])
   if source.suffix=='.v' and source.is_relative_to(common) and source.relative_to(common).parts[0] in common_dirs:
    rel=source.relative_to(common).with_suffix('.vo').as_posix()
    if (common/rel).is_file():objects.setdefault(rel,dict(source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),object_sha256=hashlib.sha256((common/rel).read_bytes()).hexdigest()))
  for rel,pin in objects.items():
   assert Path(rel).parts[0] in common_dirs and Path(rel).suffix=='.vo'
   obj=common/rel;src=obj.with_suffix('.v');dst=d/rel
   assert obj.resolve().is_relative_to(common) and src.is_file()
   assert hashlib.sha256(obj.read_bytes()).hexdigest()==pin['object_sha256']
   assert hashlib.sha256(src.read_bytes()).hexdigest()==pin['source_sha256']
   target=dst.with_suffix('.v')
   if target.exists():assert target.read_bytes()==src.read_bytes(),str(target)
   else:shutil.copyfile(src,target)
   shutil.copyfile(obj,dst)
   reused[rel]=dict(common_object=str(obj),**pin)
  status['common_model_reuse']=dict(source=str(common),objects=reused,scope='Models only; every kernel VC is compiled afresh')
 save()
 deps=['NeonLib/NeonLib.v','VektoRvv/RvvModel.v',*[f'XtRvv/{n}.v' for n in ['NeonModel','ObjectWindow','HelperFacts','Bits','Arith','RvvDomain','RvvState','Memory','GridPhase','ByteBridge','WordValues','RvvFacts','RvvArithmetic','RvvValues','RvvPhase','RvvTactics',f'RvvProfile{a.vlen}']], 'ArrayStrategies/arrays_strategy_goal.v','ArrayStrategies/arrays_strategy_proof.v',f'{ns}/rvv_goal.v']
 for n in deps:
  rel=Path(n).with_suffix('.vo').as_posix()
  if rel in reused:
   r=dict(name=Path(n).stem,command=['copy-checked-model-object',reused[rel]['common_object'],str(d/rel)],rc=0,seconds=0,source_sha256=reused[rel]['source_sha256'],object_sha256=reused[rel]['object_sha256'])
  else:r=compile(d/n,600)
  status['dependencies'].append(r);save()
  if r['rc']:print('Dependency failed:',n,flush=True);return 1
 text=(g/'rvv_goal.v').read_text();fields=re.findall(r'Axiom proof_of_(\w+) : (\w+)\.',text);assert fields and all(x==y for x,y in fields)
 names=[x for x,_ in fields if not a.select or re.search(a.select,x)]
 if a.limit:names=names[:a.limit]
 status.update(total_fields=len(fields),selected_fields=names)
 header=f'''From Coq Require Import ZArith List Lia String.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Import Mem SeparationLogic.
From XtRvv Require Import NeonModel ObjectWindow HelperFacts Bits Arith RvvDomain RvvState Memory GridPhase ByteBridge WordValues RvvFacts RvvArithmetic RvvValues RvvPhase RvvTactics RvvProfile{a.vlen}.
From VektoRvv Require Import RvvModel.
From {ns} Require Import rvv_goal.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Ltac rvv_prepare := unfold xt_rdomain, xt_rstrides, xt_rptr, xt_rcursor in *;
 repeat match goal with H : _ /\\ _ |- _ => destruct H end;
 vc_sz.
Ltac rvv_pure := first [reflexivity | assumption | lia | ring | apply xt_strideok_cases;assumption].
Ltac rvv_finish := intros; try unfold UndefStructPredvuint32m2_t, UndefStructPredvuint32m2x2_t, UndefStructPredvuint32m2x3_t, UndefStructPredvuint32m2x4_t in *; csimpl; rvv_prepare; entailer!; rvv_pure.
'''
 files=[]
 for n in names:
  body=f'unfold {n}. first [solve [left; rvv_finish] | solve [right; rvv_finish] | solve [rvv_finish]].'
  if not n.endswith('_pure') and f'Definition {n}_aux :=' in text:
   body=f'unfold {n}. intros Hpure. unfold {n}_aux. rvv_finish.'
  custom=d/'ProofSources'/(n+'.vpart')
  if custom.exists():body=custom.read_text()
  p=d/'Vc'/(n+'.v');p.write_text(header+f'Lemma proof : {n}.\nProof.\n{body}\nQed.\nPrint Assumptions proof.\n');files.append(p)
 save()
 with ThreadPoolExecutor(max_workers=a.jobs) as pool:
  for f in as_completed([pool.submit(compile,p,a.coqc_timeout) for p in files]):
   r=f.result();status['proofs'].append(r);save();print(r['name'],r['rc'],r['seconds'],flush=True)
 status['model_objects']={p.relative_to(d).as_posix():dict(source_sha256=hashlib.sha256(p.with_suffix('.v').read_bytes()).hexdigest(),object_sha256=hashlib.sha256(p.read_bytes()).hexdigest()) for n in common_dirs for p in (d/n).glob('*.vo')}
 status.update(proved=sum(p['rc']==0 for p in status['proofs']))
 status['rc']=3 if status['proved']==len(names) else 1
 save();return status['rc']
if __name__=='__main__':raise SystemExit(main())
