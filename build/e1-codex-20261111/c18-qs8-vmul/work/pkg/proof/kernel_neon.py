from environment import repo_root
"""Complete public-domain NEON body replay, using only checked strategy contracts."""
import pathlib,json,re,subprocess,concurrent.futures,time,hashlib,sys
P=pathlib.Path(__file__).resolve().parents[1];R=repo_root(P)
def proof_text(name,g,source):
 pre='''From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import CommonAuto MemoryModel ReadFacts NeonRead.
From Qs8Neon Require Import flat_goal Auto ModelAuto ReturnAuto.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
'''
 u=g+(', '+g+'_aux' if 'Definition '+g+'_aux :=' in source else '')
 if g=='test_neon_entail_wit_2':tac='''right. c18n_auto. qs8_resolve_relations. rewrite ?Z.quot_1_r,?Z.div_1_r in *.
repeat match goal with |- context[?p+?k-?p]=>replace(p+k-p) with k by lia end.
qs8_neon_vec. rewrite !qs8_neon_model_slice by lia. rewrite !Z.sub_0_r.
rewrite qs8_neon_segment_app by lia. f_equal;lia.'''
 elif g=='test_neon_entail_wit_3':tac='''right. intros;subst;c18_norm;subst;c18n_layout.
Exists ((Z.land batch 2)/2) ((Z.land batch 4)/4).
assert(cases:batch=1\/batch=2\/batch=3\/batch=4\/batch=5\/batch=6\/batch=7) by lia.
destruct cases as [E|[E|[E|[E|[E|[E|E]]]]]];subst batch;cbn;entailer!.'''
 elif re.fullmatch(r'test_neon_return_wit_[1-7]',g):tac='left. qs8_neon_return.'
 elif g=='test_neon_return_wit_8':tac='right. c18n_auto. rewrite !Z.sub_0_r. rewrite !sublist_self by (rewrite qs8_read_length by lia;reflexivity). reflexivity.'
 elif re.fullmatch(r'test_neon_partial_solve_wit_(?:13|14|26|28|30|32|34|36|45|46|58|60|62|64|66|68|91)(?:_pure)?',g) and g!='test_neon_partial_solve_wit_91_pure':
  extra='''c18n_auto;rewrite ?Z.quot_1_r,?Z.div_1_r in *;try lia;
try(match goal with |- UIntArray.full ?p ?n ?L |-- UIntArray.undef_full ?q ?m =>replace q with p by lia;replace m with n by lia;apply UIntArray.full_to_undef_full end);
try(match goal with |- UShortArray.full ?p ?n ?L |-- UShortArray.undef_full ?q ?m =>replace q with p by lia;replace m with n by lia;apply UShortArray.full_to_undef_full end);
try(match goal with |- UCharArray.undef_full ?p ?n |-- CharArray.undef_full ?q ?m =>replace q with p by lia;replace m with n by lia;change(CharArray.undef_full p n)with(UCharArray.undef_full p n);reflexivity end)'''
  tac='first [solve [right;'+extra+'] | solve ['+extra+']].'
 else:tac='first [solve [right;c18n_auto] | solve [c18n_auto] | solve [left;c18n_auto]].'
 return pre+f'Lemma {name} : {g}.\nProof. unfold {u}. {tac} Qed.\nPrint Assumptions {name}.\n'
def run(rd,coq,strategies,jobs=32,generated=None):
 assert jobs==32
 rd=pathlib.Path(rd).resolve();coq=pathlib.Path(coq).resolve();strategies=pathlib.Path(strategies).resolve();rd.mkdir(parents=True,exist_ok=True);(rd/'Proofs').mkdir()
 flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'];records=[];start=time.time()
 def compile(p,limit=300):
  cmd=['prlimit','--as=17179869184:17179869184','--','timeout',str(limit),str(R/'.local/qcp/env-exec.sh'),*flags,'-Q',str(coq/'Project'),'Qs8Model','-Q',str(coq/'NeonLib'),'NeonLib','-Q',str(coq/'VektoRvv'),'VektoRvv','-Q',str(strategies/'neon_public'),'neon_public','-Q',str(rd),'Qs8Neon',str(p)]
  t=time.time();q=subprocess.run(cmd,cwd=rd,capture_output=True,timeout=limit+30);p.with_suffix('.log').write_bytes(q.stdout+q.stderr);return {'file':str(p),'command':cmd,'rc':q.returncode,'seconds':time.time()-t}
 if generated:
  origin=pathlib.Path(generated).resolve();raw=origin.read_text();gen={'mode':'pinned generated goal replay','goal':str(origin),'sha256':hashlib.sha256(origin.read_bytes()).hexdigest()}
 else:
  out=rd/'generated';cmd=[sys.executable,str(P/'proof/public_neon.py'),'--run-dir',str(out),'--timeout','7200'];q=subprocess.run(cmd,capture_output=True,timeout=7250);(rd/'generation.log').write_bytes(q.stdout+q.stderr);gen=json.loads((out/'status.json').read_text());assert q.returncode==3 and gen['qcp_rc']==0;raw=(out/'qcp/flat_goal.v').read_text()
 (rd/'generation-status.json').write_text(json.dumps(gen,indent=2))
 for name in ['Layout','Auto','ModelAuto','ReturnAuto']:(rd/(name+'.v')).write_text((P/'proof/coq/neon'/(name+'.v')).read_text())
 source='From Qs8Neon Require Import Layout.\n'+raw;(rd/'flat_goal.v').write_text(source)
 for name in ['Layout','flat_goal','Auto','ModelAuto','ReturnAuto']:
  q=compile(rd/(name+'.v'),600);records.append(q)
  if q['rc']:(rd/'status.json').write_text(json.dumps({'partial':True,'rc':3,'records':records},indent=2));return {'rc':3}
 fields=re.findall(r'^Axiom (\w+) : (\w+)\.',source[source.index('Module Type VC_Correct.'):],re.M);assert len(fields)==169
 tasks=[]
 for n,g in fields:
  p=rd/'Proofs'/('P_'+g+'.v');p.write_text(proof_text(n,g,source));tasks.append((p,n,g))
 def one(t):
  p,n,g=t;q=compile(p);q.update(proof=n,goal=g);print(g,q['rc'],round(q['seconds'],2),flush=True);return q
 with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:proved=list(pool.map(one,tasks))
 records+=proved;complete=None
 if all(q['rc']==0 for q in proved):
  s='From Qs8Neon Require Import flat_goal.\nFrom neon_public Require Import neon_public_strategy_proof.\n'+'\n'.join('From Qs8Neon.Proofs Require Import P_'+g+'.' for n,g in fields)+'\nModule CompleteNeon <: VC_Correct.\nInclude neon_public_strategy_proof.\n'+'\n'.join('Definition '+n+' : '+g+' := P_'+g+'.'+n+'.' for n,g in fields)+'\nEnd CompleteNeon.\n'
  (rd/'Complete.v').write_text(s);complete=compile(rd/'Complete.v',600);records.append(complete)
 passed=complete is not None and all(q['rc']==0 for q in records);status={'jobs':jobs,'seconds':time.time()-start,'required_fields':169,'proved_fields':sum(q['rc']==0 for q in proved),'neon_body_proved':passed,'partial':not passed,'rc':0 if passed else 3,'records':records};(rd/'status.json').write_text(json.dumps(status,indent=2));return status
if __name__=='__main__':
 import argparse
 p=argparse.ArgumentParser();p.add_argument('--run-dir',required=True);p.add_argument('--coq-dir',required=True);p.add_argument('--strategy-dir',required=True);p.add_argument('--generated-goal');p.add_argument('--jobs',type=int,default=32);a=p.parse_args();d=pathlib.Path(a.run_dir);assert not d.exists() or not any(d.iterdir());s=run(d,a.coq_dir,a.strategy_dir,a.jobs,a.generated_goal);print(json.dumps({k:v for k,v in s.items() if k!='records'},indent=2));raise SystemExit(s['rc'])
