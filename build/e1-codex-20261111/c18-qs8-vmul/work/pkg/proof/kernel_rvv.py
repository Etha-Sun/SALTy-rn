from environment import repo_root
"""Check all RVV body obligations and instantiate the complete QCP interface.
Generation alone never gives a successful result. Every Coq process has finite
external limits; there are no load-dependent tactic timeouts.
"""
import pathlib,subprocess,json,re,time,concurrent.futures,hashlib,shutil,sys
P=pathlib.Path(__file__).resolve().parents[1]
R=repo_root(P)
def sha(p):return hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest()
def proof_text(name,goal,source):
 pre='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Public Require Import flat_goal Auto NewAuto ArrayAuto LoopAuto.
From Qs8Model Require Import MemoryModel BorrowWindow KernelModel RvvFacts ReadFacts VectorViews.
From VektoRvv Require Import RvvModel.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
'''
 unfold=goal+(', '+goal+'_aux' if 'Definition '+goal+'_aux :=' in source else '')
 if goal=='test_rvv_partial_solve_wit_1':
  tac='''intros;subst;c18_norm;subst;c18_layout.
match goal with |- context[rd_mem ?MM] => prop_apply (rd_mem_typed MM) end.
Intros. entailer!.'''
 elif re.fullmatch(r'test_rvv_partial_solve_wit_(?:1[4-9]|2[0-9]|21[4-9]|22[01])',goal):
  tac='c18_improved; first [solve [apply rd_mem_borrow_z;auto;lia] | solve [apply qs8_typed_erase;assumption] | solve [c18_array_close] | solve [c18_full_undef;cancel]].'
 elif re.fullmatch(r'test_rvv_entail_wit_1_[234]',goal):
  tac='right. c18_improved;c18_skip_cases;try congruence;try reflexivity;try lia.'
 elif re.fullmatch(r'test_rvv_entail_wit_3_[1-4]',goal):
  tac='''intros;subst;c18_norm;subst;c18_layout.
match goal with |- ?LH |-- _ =>
 match LH with context [UIntArray.full ?p ?n ?V] =>
 match LH with context [CharArray.full ?q ?k ?L] => Exists V k end end end.
entailer!;c18_norm;subst;c18_skip_cases;try congruence;try lia;try reflexivity.'''
 elif re.fullmatch(r'test_rvv_entail_wit_[24]_\d+',goal) or 'return_wit' in goal:
  tac='right. c18_loop.'
 else:tac='first [solve [right;c18_final] | solve [c18_final] | solve [left;c18_final]].'
 return pre+f'Lemma {name} : {goal}.\nProof. unfold {unfold}. {tac} Qed.\nPrint Assumptions {name}.\n'
def run(rd,coq,strategies,jobs=32,generated=None,vlens=(128,256,512)):
 assert jobs==32
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve();strategies=pathlib.Path(strategies).resolve();rd.mkdir(parents=True,exist_ok=True)
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[];start=time.time()
 def compile(v,path,limit=300):
  unit=rd/str(v)
  cmd=['prlimit','--as=17179869184:17179869184','--','timeout',str(limit),str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'Project'),'Qs8Model','-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(strategies/'public'),'public','-Q',str(unit),'Qs8Public',str(path)]
  t=time.time();p=subprocess.run(cmd,cwd=unit,capture_output=True,timeout=limit+30);path.with_suffix('.log').write_bytes(p.stdout+p.stderr)
  return {'vlen':v,'file':str(path),'command':cmd,'rc':p.returncode,'seconds':time.time()-t}
 def prepare(v):
  unit=rd/str(v);unit.mkdir();(unit/'Proofs').mkdir()
  if generated:
   origin=pathlib.Path(generated[str(v)]).resolve();raw=origin.read_text();gen={'mode':'pinned generated goal replay','goal':str(origin),'sha256':sha(origin)}
  else:
   out=unit/'generated';cmd=[sys.executable,str(P/'proof/public_rvv.py'),'--vlen',str(v),'--timeout','7200','--run-dir',str(out)]
   t=time.time();p=subprocess.run(cmd,capture_output=True,timeout=7250);(unit/'generation.log').write_bytes(p.stdout+p.stderr)
   gen=json.loads((out/'status.json').read_text());assert p.returncode==3 and gen['qcp_rc']==0,gen
   raw=(out/'qcp/flat_goal.v').read_text()
  (unit/'generation-status.json').write_text(json.dumps(gen,indent=2))
  for name in ['Layout','Auto','NewAuto','ArrayAuto','LoopAuto']:
   s=(P/'proof/coq/rvv'/(name+'.v')).read_text()
   if name=='Layout':s=re.sub(r'\b32\b',str(v//4),s)
   (unit/(name+'.v')).write_text(s)
  source='From Qs8Public Require Import Layout.\n'+raw;(unit/'flat_goal.v').write_text(source)
  rec=[]
  for name in ['Layout','flat_goal','Auto','NewAuto','ArrayAuto','LoopAuto']:
   r=compile(v,unit/(name+'.v'),600);rec.append(r)
   if r['rc']:return v,rec,[]
  fields=re.findall(r'^Axiom (\w+) : (\w+)\.',source[source.index('Module Type VC_Correct.'):],re.M)
  assert len(fields)==745,len(fields)
  tasks=[]
  for name,goal in fields:
   path=unit/'Proofs'/('P_'+goal+'.v');path.write_text(proof_text(name,goal,source));tasks.append((v,path,name,goal))
  (unit/'fields.json').write_text(json.dumps(fields,indent=2));return v,rec,tasks
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:prep=list(pool.map(prepare,vlens))
 tasks=[]
 for v,rec,ts in prep:records+=rec;tasks+=ts
 def prove(t):
  v,path,name,goal=t;r=compile(v,path);r.update(proof=name,goal=goal);print(v,goal,r['rc'],round(r['seconds'],2),flush=True);return r
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:proved=list(pool.map(prove,tasks))
 records+=proved;closures=[]
 for v in vlens:
  unit=rd/str(v);these=[x for x in proved if x['vlen']==v]
  if len(these)!=745 or any(x['rc'] for x in these):continue
  fields=json.loads((unit/'fields.json').read_text())
  s='From Qs8Public Require Import flat_goal.\nFrom public Require Import public_strategy_proof.\n'+'\n'.join('From Qs8Public.Proofs Require Import P_'+g+'.' for n,g in fields)+'\nModule CompleteKernel <: VC_Correct.\nInclude public_strategy_proof.\n'
  s+='\n'.join('Definition '+n+' : '+g+' := P_'+g+'.'+n+'.' for n,g in fields)+'\nEnd CompleteKernel.\n'
  # Every field is audited in its proof log; this module adds checked aliases only.
  (unit/'Complete.v').write_text(s)
  r=compile(v,unit/'Complete.v',900);records.append(r);closures.append(r)
 passed=len(closures)==len(vlens) and all(r['rc']==0 for r in records)
 status={'jobs':jobs,'seconds':time.time()-start,'required_kernel_fields':745*len(vlens),'proved_fields':sum(x['rc']==0 for x in proved),'body_interfaces_checked':len([r for r in closures if r['rc']==0]),'rvv_bodies_proved':passed,'partial':not passed,'rc':0 if passed else 3,'records':records}
 (rd/'status.json').write_text(json.dumps(status,indent=2));return status
if __name__=='__main__':
 import argparse
 a=argparse.ArgumentParser();a.add_argument('--run-dir',required=True);a.add_argument('--coq-dir',required=True);a.add_argument('--strategy-dir',required=True);a.add_argument('--jobs',type=int,default=32);a.add_argument('--generated-map');a.add_argument('--vlens',type=int,nargs='+',default=[128,256,512]);x=a.parse_args()
 d=pathlib.Path(x.run_dir);assert not d.exists() or not any(d.iterdir())
 s=run(d,x.coq_dir,x.strategy_dir,x.jobs,json.loads(pathlib.Path(x.generated_map).read_text()) if x.generated_map else None,x.vlens);print(json.dumps({k:v for k,v in s.items() if k!='records'},indent=2));raise SystemExit(s['rc'])
