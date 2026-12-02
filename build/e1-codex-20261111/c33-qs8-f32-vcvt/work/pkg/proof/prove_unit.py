"""Per-VC proof generation, complete module assembly, and qualified assumption audit."""
from paths import PKG
from pathlib import Path
import re,json
TACTICS='''
From C33 Require Import AddressFacts MemSplit RvvLists RvvMemory NeonLists NeonMemory Observation SpecMemory.
Ltac cvt_abs1 F := match goal with |- context[F ?p ?n ?l] =>
 tryif is_var l then fail else let X:=fresh "Xs" in set (X:=l) in *; clearbody X end.
Ltac cvt_abs := repeat first [cvt_abs1 CharArray.full | cvt_abs1 UCharArray.full | cvt_abs1 UShortArray.full | cvt_abs1 UIntArray.full | cvt_abs1 FloatArray.full].
Ltac cvt_norm := cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in *;
 repeat rewrite Z.mul_1_r in *; repeat rewrite Z.rem_1_r in *; repeat rewrite Z.mod_1_r in *;
 repeat rewrite Z.add_0_r in *; repeat rewrite Z.sub_0_r in *.
Ltac cvt_fast := intros; pre_process_default; cvt_norm;
 try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t,UndefStructPredint8x8_t,UndefStructPredint16x8_t,UndefStructPredint16x4_t,UndefStructPredint32x4_t,
 UndefStructPredvint8m2_t,UndefStructPredvint16m4_t,UndefStructPredvfloat32m8_t;
 register_addresses; cvt_abs;
 entailer_with ltac:(first [reflexivity|assumption|lia]); try lia; try tauto;
 try apply UIntArray.full_to_undef_full; try apply UShortArray.full_to_undef_full; try apply UCharArray.full_to_undef_full;
 try (apply FloatArray.undef_full_split_to_undef_full; lia); try (apply split_shift; lia);
 try match goal with |- FloatArray.undef_full ?p ?n |-- FloatArray.undef_full ?p ?m => replace n with m by lia; apply derivable1_refl end.
'''
# All names above are declared by one of the per-unit layouts. Tactic references
# to absent layout constants are removed before Coq parses the tactic.
def audit_text(text,expected,allow):
 blocks=text.count('Axioms:')+text.count('Closed under the global context')
 assert blocks==expected,(blocks,expected)
 seen=set(re.findall(r'^([A-Za-z_][\w.]*)\s*:',text,re.M))-{'Axioms'}
 assert not any('addr_of_arrow_field_inv' in x for x in seen)
 assert seen<=allow,sorted(seen-allow)
 return sorted(seen)
def prove(r,unit,ns,extra,allow,attempt="proofs"):
 label=ns+"-"+attempt
 out=unit/attempt;out.mkdir(exist_ok=False)
 g=(unit/'qcp/kernel_goal.v').read_text();s=(unit/'qcp/kernel_proof_auto.v').read_text();head=s[:s.index('Lemma ')]
 names=re.findall(r'^Axiom proof_of_(\w+)\s*:',g,re.M);assert names and len(names)==len(set(names))
 # Only reference layouts imported by this exact generated goal.
 layouts=set(re.findall(r'Definition (UndefStructPred\w+)',(unit/'layout/Layout.v').read_text())) if (unit/'layout/Layout.v').exists() else set()
 tactics=TACTICS
 a=tactics.index('try unfold UndefStructPred');b=tactics.index(';',a)
 replacement=('try unfold '+','.join(sorted(layouts))) if layouts else 'idtac'
 tactics=tactics[:a]+replacement+tactics[b:]
 vcns=ns+'VC'+re.sub('[^A-Za-z0-9]','',attempt);vf=[*extra,'-Q',out,vcns]
 def one(item):
  i,n=item;aux=f'Definition {n}_aux' in g
  start='unfold '+n+(', '+n+'_aux' if aux else '')+'. '
  start+='intro Hpure; clear Hpure. ' if aux else 'lazymatch goal with |- or _ _ => left | _ => idtac end. '
  body=start+'cvt_fast.'
  f=PKG/'proof/manual'/(n+'.txt')
  if f.exists():body=f.read_text()
  if n=='test_neon_partial_solve_wit_126':body=start+'''cvt_fast. replace (output+4*4+2*4) with (output+(4+2)*4) by ring.
match goal with |- context[UIntArray.full ?p ?n ?v] => sep_apply (UIntArray.full_to_undef_full p n v) end. entailer!.'''
  path=out/f'VC{i:03}.v';path.write_text(head+tactics+f'\nLemma proof_of_{n} : {n}.\nProof. '+body+' Qed.\n')
  rc,_=r.coq(label+'-'+n,path,vf,expected=None,seconds=300)
  return dict(name=n,module=path.stem,rc=rc)
 results=r.pool(one,enumerate(names));state=dict(required=names,results=results,all_closed=all(x['rc']==0 for x in results),passed=False)
 (out/'status.json').write_text(json.dumps(state,indent=2)+'\n')
 if not state['all_closed']:raise RuntimeError(ns+': pending '+str([x['name'] for x in results if x['rc']]))
 strategies=['c33_array_strategy_proof']+(['c33_compare_array_strategy_proof'] if 'Spec' in ns else [])
 assembly=f'From {ns} Require Import kernel_goal.\nFrom {vcns} Require Import '+' '.join(x['module'] for x in results)+'.\nFrom C33Strategies Require Import '+' '.join(strategies)+'.\nModule Checked <: VC_Correct.\n'
 assembly+='\n'.join('Include '+x+'.' for x in strategies)+'\n'
 assembly+='\n'.join('Include '+x['module']+'.' for x in results)+'\nEnd Checked.\n'
 (out/'Final.v').write_text(assembly);r.coq(label+'-Final',out/'Final.v',vf)
 audit=f'Require {vcns}.Final.\n'
 audit+='\n'.join(f'Print Assumptions {vcns}.Final.Checked.proof_of_{n}.' for n in names)+'\n'
 strategy_count=0
 for file in strategies:
  for name in re.findall(r'^Lemma (\w+)',(r.rd/'coq/strategies'/f'{file}.v').read_text(),re.M):
   audit+=f'Print Assumptions {vcns}.Final.Checked.{name}.\n';strategy_count+=1
 (out/'Audit.v').write_text(audit);_,log=r.coq(label+'-Audit',out/'Audit.v',vf)
 state.update(passed=True,assumptions=audit_text(log,len(names)+strategy_count,allow))
 (out/'status.json').write_text(json.dumps(state,indent=2)+'\n')
 return state
