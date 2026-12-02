#!/usr/bin/env python3
"""Fresh two-call proof, exact entry-precondition witness, and refutation audit."""
import argparse,pathlib,json,re,shutil,subprocess,time,concurrent.futures,hashlib
p=argparse.ArgumentParser();p.add_argument('--build',required=True);p.add_argument('--run-dir',required=True);p.add_argument('--jobs',type=int,default=32);a=p.parse_args()
assert a.jobs==32
P=pathlib.Path(__file__).resolve().parents[1];R=P.parents[4];out=pathlib.Path(a.run_dir).resolve();b=pathlib.Path(a.build).resolve()
out.mkdir(parents=True,exist_ok=True);assert not any(out.iterdir())
flags=json.loads((R/'.local/qcp/runtime/coq-flags.json').read_text())['flags'][2:]
records=[]
def run(cmd,log,limit):
 t=time.time();q=subprocess.run(list(map(str,cmd)),capture_output=True,timeout=limit)
 log.write_bytes(q.stdout+q.stderr);records.append(dict(argv=list(map(str,cmd)),rc=q.returncode,seconds=time.time()-t,log=str(log)))
 return q.returncode
def balanced(text,start):
 depth=0
 for i in range(start,len(text)):
  if text[i]=='(':depth+=1
  elif text[i]==')':
   depth-=1
   if not depth:return text[start:i+1],i+1
 raise ValueError('unbalanced binder')
def profile(isa):
 N={'rvv128':16,'rvv256':32,'rvv512':64}[isa];ns='DwconvPair'+isa[3:];d=out/isa
 rc=run(['python3',P/'proof/run_pair_qcp.py',isa,d],out/(isa+'-generation.log'),700)
 if rc!=3:return False
 gen=d/'generated';goal=(gen/'kernel_goal.v').read_text();auto=(gen/'kernel_proof_auto.v').read_text()
 names=re.findall(r'^Axiom proof_of_(\w+) :',goal,re.M);assert len(names)==6
 extra=sum((['-Q',str(b/x),x]for x in ['Dwconv','NeonLib','VektoRvv']),[])+['-Q',str(gen),ns]
 def coq(file):
  return run(['prlimit','--as=34359738368','timeout','300',R/'.local/qcp/env-exec.sh','coqc',*flags,*extra,gen/file],gen/(file+'.log'),320)==0
 if not coq('kernel_goal.v'):return False
 head=auto[:auto.index('Lemma ')]+'\nFrom Dwconv Require Import SourceTactics KernelTactics.\n'
 final=head+'Module Checked : '+ns+'.kernel_goal.VC_Correct.\nInclude Dwconv.dw_maps_strategy_proof.CheckedMaps.\n'
 for name in names:
  if name.endswith('_return_wit_1'):tactic='source_prepare;Exists O2_2 O2;source_frame_fast'
  elif name.endswith('_safety_wit_1'):tactic='source_prepare;entailer!'
  elif name.endswith('_pure'):tactic='source_prepare;repeat first[assumption|split|reflexivity];lia'
  else:tactic='intros _;unfold '+name+'_aux;source_prepare;source_frame_fast'
  final+='Lemma proof_of_'+name+' : '+name+'.\nProof. timeout 30(unfold '+name+';'+tactic+'). Qed.\n'
 final+='End Checked.\nDefinition all_fields := '+'conj Checked.proof_of_'+names[0]+' ('
 final+='conj Checked.proof_of_'+names[1]+' ('+'conj Checked.proof_of_'+names[2]+' ('+'conj Checked.proof_of_'+names[3]+' ('+'conj Checked.proof_of_'+names[4]+' ('+'conj Checked.proof_of_'+names[5]+' I))))).\nPrint Assumptions all_fields.\n'
 (gen/'Final.v').write_text(final)
 if not coq('Final.v'):return False
 # Generate the public (refuted) contract as well. Its postcondition is copied
 # verbatim into the counterexample theorem; its false VC_Correct is not assumed.
 claim=d/'claim'
 if run(['python3',P/'proof/run_pair_qcp.py',isa,claim,'public'],d/'claim-generation.log',700)!=3:return False
 cgen=claim/'generated';extra+=['-Q',str(cgen),'DwconvClaim'+isa[3:]]
 if not coq(str(cgen/'kernel_goal.v')):return False
 public_goal=(cgen/'kernel_goal.v').read_text()
 pos=public_goal.index('Definition equivalent_return_wit_1 :=')
 public_return=public_goal[pos:public_goal.index('\nDefinition ',pos+12)]
 claim_binders=public_return[public_return.index('forall ')+7:public_return.index('(PreH1 ')].strip()
 claim_post=public_return.split('|--',1)[1].strip()
 # QCP may offer full-spatial OR pure entailment versions of a VC. The first
 # branch's complete postcondition is the public function's actual Ensure.
 separator='\n) '+chr(92)+'/\n('
 if separator in claim_post:claim_post=claim_post.split(separator,1)[0].strip()
 else:
  assert claim_post.endswith('.');claim_post=claim_post[:-1].strip()
 assert 'dw_pair_observed' in claim_post and not re.search(r'\bO2(?:_2)?\b',claim_post)
 # Copy the actual first-call antecedent, not a separately hand-written domain.
 start=goal.index('Definition equivalent_partial_solve_wit_1_aux :=')
 pre=goal[start:goal.index('|--',start)]
 bind_start=pre.index('forall ')+7;hyp_start=pre.index('(PreH1 ')
 binders=pre[bind_start:hyp_start].strip();pos=hyp_start;conditions=[]
 assert re.findall(r'\((\w+)\s*:',claim_binders)==re.findall(r'\((\w+)\s*:',binders)+['O2','O2_2']
 while pre[pos:].lstrip().startswith('(PreH'):
  pos+=len(pre[pos:])-len(pre[pos:].lstrip());block,pos=balanced(pre,pos)
  conditions.append(block[block.index(':')+1:-1].strip())
 assert len(conditions)==32
 heap=pre[pre.index(',\n',pos)+2:].strip()
 entry=head+'From Dwconv Require Import CallWitnessConditions CallObservation.\nDefinition actual_entry_pre '+binders+' : Assertion :=\n'
 entry+='\n && '.join('“'+x+'”'for x in conditions)+'\n && '+heap+'.\n'
 entry+='Definition actual_claim_post '+claim_binders+' : Assertion :=\n'+claim_post+'.\n'
 inst='actual_entry_pre 512 0 0 0 0 24 496 480 368 344 1 4 vf cex_hi cex_lo cex_O cex_O cw_WB cw_WA cw_P cw_F cw_DB cw_DA'
 claim_inst=inst.replace('actual_entry_pre','actual_claim_post',1)+' cex_O cex_O'
 entry+='''Theorem actual_entry_nonempty : forall vf,
 vsl_ok '''+str(N)+''' vf ->dw_param_min_addr 512=512 ->dw_param_max_addr 512=516 ->
 exists s:model,('''+inst+''')s.
Proof.
 intros vf Hv Lmin Lmax.
 destruct cw_heap_nonempty as[s Hheap]. exists s.
 pose proof(cw_valid 480 ltac:(lia))as HA.
 pose proof(cw_valid 496 ltac:(lia))as HB.
 pose proof cw_distinct_A as HDA. pose proof cw_distinct_B as HDB.
 destruct cw_param_cells_present as[Hmin Hmax]. destruct cw_bound_values as[Hlo Hhi].
 unfold actual_entry_pre.
 unfold dw_param_min_addr in Lmin;unfold dw_param_max_addr in Lmax.
 rewrite Lmin,Lmax. unfold andp,coq_prop.
 repeat first[assumption|split|reflexivity|lia].
 assert(Hassoc:(dw_data cw_F ** (dw_ptr_data cw_P ** (dw_output cw_WA cex_O ** dw_output cw_WB cex_O)))|--
 (dw_data cw_F ** dw_ptr_data cw_P ** dw_output cw_WA cex_O ** dw_output cw_WB cex_O)).
 { opaque_leaves;sepcon_assoc_change;fast_cancel. }
 exact(Hassoc s Hheap).
Qed.
Theorem actual_typed_counterexample :
 dw_param_min_addr 512=512 ->dw_param_max_addr 512=516 ->
 exists vf s, and (('''+inst+''')s)
 (forall A B,
 dw_result_related cw_WA cw_DA cex_O(dw_A_result cw_F cw_P cw_DA cex_lo cex_hi cex_O)A ->
 dw_result_related cw_WB cw_DB cex_O(dw_B_result vf cw_F cw_P cw_DB cex_lo cex_hi cex_O)B ->
 ~dw_pair_observed cw_DA cw_DB A B).
Proof.
 intros Lmin Lmax.
 pose proof(cw_vf_ok '''+str(N)+''' ltac:(lia))as Hv.
 destruct(actual_entry_nonempty (cw_vf '''+str(N)+''') Hv Lmin Lmax)as[s Hs].
 exists(cw_vf '''+str(N)+'''),s;split;[exact Hs|].
 intros A B HA HB;exact(cw_public_claim_refuted '''+str(N)+''' (cw_vf '''+str(N)+''')A B ltac:(lia) Hv HA HB).
Qed.
Print Assumptions actual_entry_nonempty.
Print Assumptions actual_typed_counterexample.
'''
 entry+='''Theorem actual_public_post_impossible : forall vf,
 vsl_ok '''+str(N)+''' vf ->forall s:model,~('''+claim_inst+''')s.
Proof.
 intros vf Hv s Hpost. unfold actual_claim_post in Hpost.
 destruct Hpost as[B[A Hpost]]. unfold andp,coq_prop in Hpost.
 eapply(cw_public_claim_refuted '''+str(N)+''' vf A B ltac:(lia) Hv);tauto.
Qed.
Theorem actual_c_counterexample :
 dw_param_min_addr 512=512 ->dw_param_max_addr 512=516 ->
 exists vf s, and (('''+inst+''')s)
 (forall post:model,~('''+claim_inst+''')post).
Proof.
 intros Lmin Lmax. pose proof(cw_vf_ok '''+str(N)+''' ltac:(lia))as Hv.
 destruct(actual_entry_nonempty(cw_vf '''+str(N)+''')Hv Lmin Lmax)as[s Hs].
 exists(cw_vf '''+str(N)+'''),s;split;[exact Hs|].
 apply actual_public_post_impossible;exact Hv.
Qed.
Print Assumptions actual_public_post_impossible.
Print Assumptions actual_c_counterexample.
'''
 (gen/'Witness.v').write_text(entry)
 (gen/'entry-extraction.json').write_text(json.dumps(dict(conditions=conditions,binders=binders,heap=heap,source='equivalent_partial_solve_wit_1_aux',public_post=claim_post,public_post_binders=claim_binders,public_goal_sha256=hashlib.sha256(public_goal.encode()).hexdigest(),layout_premises=['min(512)=512','max(512)=516']),indent=2)+'\n')
 return coq('Witness.v')
def guarded(isa):
 try:return profile(isa)
 except Exception as e:
  records.append(dict(isa=isa,kind='driver-error',error=repr(e)))
  (out/(isa+'-error.txt')).write_text(repr(e)+'\n');return False
with concurrent.futures.ThreadPoolExecutor(max_workers=a.jobs)as pool:result=list(pool.map(guarded,['rvv128','rvv256','rvv512']))
passed=all(result)
(out/'status.json').write_text(json.dumps(dict(argv=__import__('sys').argv,jobs=a.jobs,records=records,profiles=result,passed=passed,rc=0 if passed else 1,scope='caller and typed refutation; whole package status belongs to check.py'),indent=2)+'\n')
print('caller/typed refutation',result,flush=True)
raise SystemExit(0 if passed else 1)
