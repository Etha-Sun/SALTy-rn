From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C21 Require Import Model Arithmetic.
Import ListNotations.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition mul_piece k n X Y := mul_values n (sublist k (Zlength X) X) (sublist k (Zlength Y) Y).
Lemma Znth_vgen_tail : forall A n (g:Z->A) T j d,
 0<=j<n -> Znth j (vgen n g ++ T) d = g j.
Proof. intros. rewrite app_Znth1;[rewrite Znth_vgen by lia;reflexivity|rewrite Zlength_vgen by lia;lia]. Qed.
Lemma rvv_mul_block : forall k n X Y Ta Tb Tc,
 0<=k -> 0<=n -> k+n<=Zlength X -> k+n<=Zlength Y ->
 rv_vse_f32_list n (rv_vfmul_vv_list n
 (rv_vle_f32_list n (sublist k (Zlength X) X) ++ Ta)
 (rv_vle_f32_list n (sublist k (Zlength Y) Y) ++ Tb) ++ Tc) = mul_piece k n X Y.
Proof.
 intros. unfold rv_vse_f32_list,rv_vfmul_vv_list,vmap2,rv_vle_f32_list,mul_piece,mul_values.
 apply (proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite !Zlength_vgen by lia; reflexivity.
 - intros j Hj. rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia. repeat rewrite Znth_vgen_tail by lia. reflexivity.
Qed.
Lemma neon_store_slice : forall k l n total X Y A B R,
 0<=k -> 0<=l -> 0<=n -> l+n<=4 ->
 k+4<=Zlength X -> k+4<=Zlength Y -> k+l+n<=total ->
 mul_ok total X Y -> n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B -> n_vmulq_f32_rel A B R ->
 sublist l (l+n) (n_vst1q_f32 R) = mul_piece (k+l) n X Y.
Proof.
 intros k l n total X Y A B R Hk Hl Hn H4 HX HY Htot Hok HA HB HR.
 assert (HL : Zlength(n_vst1q_f32 R)=4) by (unfold n_vst1q_f32;apply Zlength_ngen;lia).
 apply (proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_sublist by lia. unfold mul_piece. rewrite mul_values_length by lia. lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   rewrite (neon_mul_lane k total X Y A B R (j+l)) by (try assumption;lia).
   unfold mul_piece,mul_values. rewrite !Znth_vgen by lia.
   rewrite !Znth_sublist by lia. replace (j+l+k) with (j+(k+l)) by lia. reflexivity.
Qed.
Lemma store_low_slice : forall V, n_vst1_f32(n_vget_low_f32 V)=sublist 0 2(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V, n_vst1_lane_f32(n_vget_low_f32 V) 0=sublist 0 1(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V, n_vst1_lane_f32(n_vget_high_f32 V) 0=sublist 2 3(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma join_mul_block : forall p k n X Y B,
 0<=k -> 0<=n -> k+n<=Zlength X -> k+n<=Zlength Y ->
 B=mul_piece k n X Y ->
 FloatArray.full p k (mul_values k X Y) ** FloatArray.full(p+k*4) n B |--
 FloatArray.full p (k+n) (mul_values(k+n) X Y).
Proof.
 intros p k n X Y B Hk Hn HX HY HB. subst B. unfold mul_piece.
 pose proof(FloatArray.full_merge_to_full p k (k+n) (mul_values k X Y)
 (mul_values n (sublist k (Zlength X) X) (sublist k (Zlength Y) Y)) ltac:(lia)) as H.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H.
 replace(k+n-k)with n in H by lia. rewrite mul_values_append in H by lia. exact H.
Qed.
Lemma aligned_tail_cases : forall batch, 0<=batch<16 -> Z.rem batch 4=0 ->
 batch=0 \/ batch=4 \/ batch=8 \/ batch=12.
Proof. intros batch H Hr; pose proof (Z.quot_rem batch 4 ltac:(lia));lia. Qed.
Print Assumptions rvv_mul_block.
Print Assumptions neon_store_slice.
Print Assumptions join_mul_block.
