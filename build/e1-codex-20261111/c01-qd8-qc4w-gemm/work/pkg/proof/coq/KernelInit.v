From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelVectors.
Require Import VektoRvv.RvvModel QC4W.NibbleModel.
Local Open Scope Z_scope.
Lemma initial_acc : forall vl p zp A Tail,
 0<=vl ->
 rv_vmul_vx_i32_list vl (app (rv_vle_s32_list vl (sums p)) Tail) zp=
 vacc_model 0 vl p zp A.
Proof.
 intros;unfold rv_vmul_vx_i32_list,rv_vle_s32_list,vmap1,vacc_model.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia;rewrite Znth_app_vgen by lia.
   reflexivity.
Qed.
Lemma initial_weights : forall K vl p,
 0<K ->0<=vl<=16 ->
 rv_vle_s8_list vl (sublist 0 (8*rounded_depth K) (weights p))=
 wb_model K 0 vl p.
Proof.
 intros;pose proof(rounded_depth_positive K ltac:(lia));unfold rv_vle_s8_list,wb_model.
 rewrite loaded_pair_entry by (apply rounded_depth_positive;lia).
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia;rewrite Znth_sublist0 by lia.
   replace (16*0+j) with j by ring;reflexivity.
Qed.
Print Assumptions initial_acc.
Print Assumptions initial_weights.

Lemma initial_acc_slice : forall vl p zp A Tail,
 0<=vl<=16 ->
 rv_vmul_vx_i32_list vl (app (rv_vle_s32_list vl (sublist 0 16 (sums p))) Tail) zp=
 vacc_model 0 vl p zp A.
Proof.
 intros;unfold rv_vmul_vx_i32_list,rv_vle_s32_list,vmap1,vacc_model.
 apply(proj2(list_eq_ext _ _ 0));split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia;rewrite Znth_app_vgen by lia.
   rewrite Znth_sublist0 by lia;reflexivity.
Qed.
Print Assumptions initial_acc_slice.
