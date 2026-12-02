From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import RvvFacts.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma qs8_s8_idempotent : forall z,RvvModel.s8(RvvModel.s8 z)=RvvModel.s8 z.
Proof. intro z. apply qs8_s8_id. apply s8_range. Qed.
Lemma qs8_store_min_id : forall n A,0<=n ->
 rv_vse_s8_list n (rv_vmin_s8_list n A 127)=rv_vse_s8_list n A.
Proof.
 intros n A Hn. unfold rv_vse_s8_list,rv_vmin_s8_list,vmap1.
 apply qs8_vgen_ext. intros j Hj. rewrite Znth_vgen by lia. rewrite qs8_s8_u8.
 change (RvvModel.s8 127) with 127. rewrite Z.min_l;[apply qs8_s8_idempotent|pose proof(s8_range(Znth j A 0));lia].
Qed.
Lemma qs8_store_min_max_id : forall n A hi,0<=n ->
 rv_vse_s8_list n (rv_vmin_s8_list n (rv_vmax_s8_list n A (-128)) hi)=
 rv_vse_s8_list n (rv_vmin_s8_list n A hi).
Proof.
 intros n A hi Hn. unfold rv_vse_s8_list,rv_vmin_s8_list,rv_vmax_s8_list,vmap1.
 apply qs8_vgen_ext. intros j Hj. repeat rewrite Znth_vgen by lia. rewrite !qs8_s8_u8.
 change (RvvModel.s8 (-128)) with (-128). rewrite Z.max_l;[now rewrite qs8_s8_idempotent|pose proof(s8_range(Znth j A 0));lia].
Qed.
Print Assumptions qs8_store_min_id.
Print Assumptions qs8_store_min_max_id.
Lemma qs8_store_tail : forall n A T,0<=n<=Zlength A ->
 rv_vse_s8_list n (A++T)=rv_vse_s8_list n A.
Proof.
 intros n A T Hn. unfold rv_vse_s8_list. apply qs8_vgen_ext. intros j Hj.
 rewrite app_Znth1 by lia. reflexivity.
Qed.
Print Assumptions qs8_store_tail.
