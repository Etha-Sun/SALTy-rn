Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg33Rvv128.unit_goal C03Msg33Rvv128.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.AddressEq.

Require Import C03Msg27Support.EntryFacts C03Msg27Support.RvvPacked C03Msg29bSupport.IgemmBounds.
Ltac rvv_head t := lazymatch t with ?f ?x=>rvv_head f|_=>constr:(t)end.
Ltac rvv_list_head h := first[constr_eq h rv_vfmacc_vf_list|constr_eq h rv_vle_f32_list|constr_eq h rv_vfmin_vv_list|constr_eq h rv_vfmax_vv_list].
Ltac abstract_rvv_values :=
 repeat multimatch goal with |-context[app ?x ?t]=>let h:=rvv_head x in rvv_list_head h;
  let V:=fresh "RememberedVector"in let E:=fresh "VectorEquation"in remember(app x t)as V eqn:E in *;clear E end;
 repeat multimatch goal with |-context[rv_vfmv_v_f_list ?n ?f]=>
  let V:=fresh "RememberedBound"in let E:=fresh "BoundEquation"in remember(rv_vfmv_v_f_list n f)as V eqn:E in *;clear E end.
Require Import C03Msg27Support.RvvArithmetic.
Lemma checked_loaded_weights_at : forall n depth b d vl W Masks T bw wp,
 0<n ->0<=depth ->0<=b<GemmModel.panel_count n ->0<=d<depth ->0<=vl<=8 ->
 packed_wf n depth W Masks ->wp=bw+32*(b*(depth+1)+1+d) ->
 rvv_weights_vec vl n depth d (8*b) W
 (rv_vle_f32_list vl
 (sublist ((wp-(bw+32*((wp-bw)÷32)))÷4)
 (Znth ((wp-bw)÷32) Masks 0)
 (sublist (8*((wp-bw)÷32)) (8*((wp-bw)÷32)+Znth((wp-bw)÷32)Masks 0)W))++T).
Proof.
 intros n depth b d vl W Masks T bw wp HN HD HB Hstep HV WF HW.
 assert(HG:(wp-bw)÷32=b*(depth+1)+1+d)by(
 rewrite HW;replace(bw+32*(b*(depth+1)+1+d)-bw)with((b*(depth+1)+1+d)*32)by ring;
 rewrite Z.quot_mul by lia;reflexivity).
 assert(HI:(wp-(bw+32*((wp-bw)÷32)))÷4=0)by(
 rewrite HG,HW;replace(bw+32*(b*(depth+1)+1+d)-(bw+32*(b*(depth+1)+1+d)))with 0 by ring;reflexivity).
 rewrite HI,HG.
 replace(8*b)with(8*b+0)by ring.
 apply C03Msg27Support.RvvPacked.rvv_packed_weight_vec;assumption||lia.
Qed.
Lemma checked_flat_fma_step : forall K zero off entries refs blocks e d vl n depth step col W C B T,
 0<K ->input_mapping K zero off entries refs blocks ->
 0<=e<Zlength refs ->0<=d<K ->depth=total_depth K refs ->step=e*K+d+1 ->
 rvv_acc_vec vl n depth (e*K+d) col (flat_inputs blocks refs K) W C ->
 rvv_weights_vec vl n depth (e*K+d) col W B ->
 rvv_acc_vec vl n depth step col (flat_inputs blocks refs K) W
 (rv_vfmacc_vf_list vl C B (bits32(Znth d (input_window blocks refs K e) fp32_zero))++T).
Proof.
 intros K zero off entries refs blocks e d vl n depth step col W C B T HK HM HE HD HDepth HStep HC HB.
 subst depth step.
 change (rvv_acc_vec vl n (total_depth K refs) (e*K+d+1) col (flat_inputs blocks refs K) W
 (rv_vfmacc_vf_list vl C B (ibits(input_window blocks refs K e)d)++T)).
 apply(C03Msg27Support.EntryFacts.rvv_igemm_fma_vec K zero off entries refs blocks e d vl n col W C B T);assumption.
Qed.
Ltac prove_fma_chain kc ze off entries := first[assumption|
 lazymatch goal with |-rvv_acc_vec ?vl ?n ?depth ?step ?col ?A ?W ?V=>
 multimatch goal with H:rvv_acc_vec vl n depth ?old col A W V|-_=>
 replace step with old by ring;exact H end end|

 lazymatch goal with
 |-rvv_acc_vec ?vl ?n ?depth ?step ?col (flat_inputs ?blocks ?refs ?K) ?W
 (app(rv_vfmacc_vf_list ?vl ?C ?B (bits32(Znth ?d (input_window ?blocks ?refs ?K ?e) fp32_zero)))?T)=>
 lazymatch col with (n-?cnt)+?offset=>
 let j:=eval vm_compute in (offset÷8)in let b:=constr:((n-cnt)÷8+j)in
 let HK:=fresh in assert(HK:0<K)by(pose proof(Z.quot_le_lower_bound kc 4 1 ltac:(lia)ltac:(lia));lia);
 let HE:=fresh in assert(HE:0<=e<Zlength refs)by lia;
 let HD:=fresh in assert(HD:0<=d<K)by(
  lazymatch d with (Z.quot ?delta 4)+?o=>
   pose proof(Z.quot_rem delta 4 ltac:(lia));
   pose proof(Z.quot_rem kc 4 ltac:(lia));
   first[solve[lia]|
   repeat multimatch goal with H:?ke = kc÷4 |- _=>is_var ke;subst ke end;
   pose proof(C03Msg27Support.RvvArithmetic.unroll_four_bounds K (delta÷4) ltac:(lia)ltac:(lia)ltac:(assumption)ltac:(lia));lia]
  end);
 let HDepth:=fresh in assert(HDepth:depth=total_depth K refs)by(
  unfold total_depth;match goal with HL:Zlength refs= ?count|-_=>rewrite HL end;ring);
 let HCol:=fresh in assert(HCol:col=8*b)by(
  let HA:=fresh in assert(HA:Z.rem(n-cnt)8=0)by(first[assumption|rewrite Z.rem_mod_nonneg by lia;assumption]);
 pose proof(Z.quot_rem(n-cnt)8 ltac:(lia));lia);
 let HBnd:=fresh in assert(HBnd:0<=b<GemmModel.panel_count n)by(
  assert(0<=col<n)by lia;unfold GemmModel.panel_count;
  pose proof(Z.div_mod(n+7)8 ltac:(lia));pose proof(Z.mod_pos_bound(n+7)8 ltac:(lia));lia);
 lazymatch B with
 |app(rv_vle_f32_list vl (sublist ?idx (Znth (Z.quot (?wp-?bw)32) ?Masks 0) ?window))?TB=>
  let HAddr:=fresh in assert(HAddr:wp=bw+32*(b*(depth+1)+1+(e*K+d)))by(
   repeat rewrite sizeof_float;repeat rewrite sizeof_ptr;try(change Arch64.ptr_size_Z with 8);
   repeat multimatch goal with H : ?x = ?v |- ?G =>is_var x;lazymatch G with context[x]=>progress rewrite H end end;ring);
  let HVL:=fresh in assert(HVL:0<=vl<=8)by(first[lia|
   match goal with H:vl=Z.min ?cnt 8|-_=>
    assert(0<=Z.min cnt 8)by(apply Z.min_glb;lia);
    assert(Z.min cnt 8<=8)by(apply Z.le_min_r);lia end]);
  let HW:=fresh in assert(HW:rvv_weights_vec vl n depth (e*K+d)col W B)by(
   rewrite HCol;apply(checked_loaded_weights_at n depth b (e*K+d)vl W Masks TB bw wp);
   [lia|apply Z.mul_nonneg_nonneg;lia|exact HBnd|clear -HK HE HD HDepth;unfold total_depth in HDepth;nia|exact HVL|assumption|exact HAddr]);
  eapply(checked_flat_fma_step K ze off entries refs blocks e d vl n depth step col W C B T);
  [exact HK|assumption|exact HE|exact HD|exact HDepth|
   first[ring|
    lazymatch step with ?prefix+Z.quot(?a+?off-?addr)4=>
    let j:=eval vm_compute in(off÷4)in
    replace(a+off-addr)with((a-addr)+4*j)by ring;
    rewrite(C03Msg27Support.RvvArithmetic.exact_quot_shift(a-addr)4 j)by(assumption||lia);ring end]|
   prove_fma_chain kc ze off entries|exact HW]
 end end end].
Lemma proof_of_test_rvv_entail_wit_4:C03Msg33Rvv128.unit_goal.test_rvv_entail_wit_4.
Proof. unfold C03Msg33Rvv128.unit_goal.test_rvv_entail_wit_4;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
match goal with |- ?P |-- _=>
 let V3:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc3"]=>constr:(V)end end in
 let V2:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc2"]=>constr:(V)end end in
 let V1:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc1"]=>constr:(V)end end in
 let V0:=multimatch P with context[UIntArray.full ?p ?n ?V]=>lazymatch p with context["vacc0"]=>constr:(V)end end in
 Exists V3 V2 V1 V0
end.
repeat multimatch goal with |- _ |-- ?Q=>
 multimatch Q with context[rvv_acc_vec ?vl ?n ?depth ?step ?col ?A ?W (app(rv_vfmacc_vf_list ?v ?C ?B ?scalar)?T)]=>
 let HA:=fresh "FmaAcc"in
 assert(HA:rvv_acc_vec vl n depth step col A W (app(rv_vfmacc_vf_list v C B scalar)T))by(prove_fma_chain KC ZE OF Entries);
 let VV:=fresh "FmaValue"in let EV:=fresh in remember(app(rv_vfmacc_vf_list v C B scalar)T)as VV eqn:EV in *;clear EV
end end.

repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.quot (?a+?s-?base)4] =>
 let j:=eval vm_compute in(s÷4)in
 let EQ:=fresh "AdvancedQuotient"in
 assert(EQ:(a+s-base)÷4=(a-base)÷4+j)by(
 replace(a+s-base)with((a-base)+4*j)by ring;
 apply C03Msg27Support.RvvArithmetic.exact_quot_shift;assumption||lia);
 let HU:=fresh "AdvancedBound"in
 assert(HU:(a-base)÷4+j<=KC÷4)by(
 pose proof(Z.quot_rem(a-base)4 ltac:(lia));pose proof(Z.quot_rem KC 4 ltac:(lia));
 first[solve[lia]|
 repeat multimatch goal with H:?ke = KC÷4 |- _=>is_var ke;subst ke end;
 pose proof(C03Msg27Support.RvvArithmetic.unroll_four_bounds (KC÷4)((a-base)÷4)ltac:(lia)ltac:(lia)ltac:(assumption)ltac:(lia));lia]);
 rewrite EQ in *
 end end.
repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.rem (?a+?s-?base)4] =>
 let j:=eval vm_compute in(s÷4)in let EQ:=fresh "AdvancedAlignment"in
 assert(EQ:Z.rem(a+s-base)4=0)by(
 pose proof(Z.quot_rem(a-base)4 ltac:(lia));
 replace(a+s-base)with((((a-base)÷4)+j)*4)by lia;rewrite Z.rem_mul by lia;reflexivity);
 rewrite EQ in *
 end end.
repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.modulo (?a+?s-?base)4] =>
 let j:=eval vm_compute in(s÷4)in let EQ:=fresh "AdvancedAlignment"in
 assert(EQ:Z.modulo(a+s-base)4=0)by(
 replace(a+s-base)with((a-base)+j*4)by ring;rewrite Z.mod_add by lia;assumption);
 rewrite EQ in *
 end end.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
qcp_zero_normalize;normalize_register_fields.
repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.rem (?a+?s-?base)4] =>
 let j:=eval vm_compute in(s÷4)in let EQ:=fresh "AdvancedAlignment"in
 assert(EQ:Z.rem(a+s-base)4=0)by(
 pose proof(Z.quot_rem(a-base)4 ltac:(lia));
 replace(a+s-base)with((((a-base)÷4)+j)*4)by lia;rewrite Z.rem_mul by lia;reflexivity);
 rewrite EQ in *
 end end.
repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.modulo (?a+?s-?base)4] =>
 let j:=eval vm_compute in(s÷4)in let EQ:=fresh "AdvancedAlignment"in
 assert(EQ:Z.modulo(a+s-base)4=0)by(
 replace(a+s-base)with((a-base)+j*4)by ring;rewrite Z.mod_add by lia;assumption);
 rewrite EQ in *
 end end.

repeat multimatch goal with |- _ |-- ?Q =>
 multimatch Q with context[Z.rem (?q+?s)4] =>
 let j:=eval vm_compute in(s÷4)in let EQ:=fresh "CounterAlignment"in
 assert(EQ:Z.rem(q+s)4=0)by(
 pose proof(Z.quot_rem q 4 ltac:(lia));
 replace(q+s)with((q÷4+j)*4)by lia;rewrite Z.rem_mul by lia;reflexivity);
 rewrite EQ in *
 end end.
abstract_rvv_values.
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros.
- unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];first[solve[ring]|lia].
- try unfold UndefStructPredvfloat32m4_t;normalize_register_fields;cancel_checked.
Qed.
