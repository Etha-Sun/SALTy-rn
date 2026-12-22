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
Definition neon_slice (n off : Z) (V : list Z) : list fp32 :=
 ngen n (fun j => of32 (lane (off+j) V)).
Lemma slice_length : forall n off V, 0 <= n -> Zlength (neon_slice n off V) = n.
Proof. intros. apply Zlength_ngen;assumption. Qed.
(* One NEON block: its first n lanes extend the related prefix. Holds for any lane contents (NaN, Inf, ...). *)
Lemma append_neon : forall k n X Y A B R O,
 0<=k -> 0<=n<=4 -> k+4<=Zlength X -> k+4<=Zlength Y ->
 mul_related k X Y O ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B -> n_vmulq_f32_rel A B R ->
 mul_related (k+n) X Y (O ++ neon_slice n 0 R).
Proof.
 intros k n X Y A B R O Hk Hn HX HY [HO HP] HA HB HR.
 split; [rewrite Zlength_app,slice_length by lia;lia|].
 intros i Hi. destruct (Z_lt_dec i k).
 - rewrite app_Znth1 by lia. apply HP;lia.
 - rewrite app_Znth2 by lia. rewrite HO.
   unfold neon_slice. rewrite Znth_ngen by lia.
   replace (0+(i-k)) with (i-k) by lia.
   pose proof (neon_mul_lane k X Y A B R (i-k) ltac:(lia) HX HY ltac:(lia) HA HB HR) as H.
   replace (k+(i-k)) with i in H by lia. exact H.
Qed.
Lemma store4_slice : forall V, n_vst1q_f32 V = neon_slice 4 0 V.
Proof. reflexivity. Qed.
Lemma store2_slice : forall V, n_vst1_f32 (n_vget_low_f32 V) = neon_slice 2 0 V.
Proof. reflexivity. Qed.
Lemma store1_slice : forall V, n_vst1_lane_f32 (n_vget_low_f32 V) 0 = neon_slice 1 0 V.
Proof. reflexivity. Qed.
Lemma store3_slice : forall V,
 n_vst1_f32 (n_vget_low_f32 V) ++ n_vst1_lane_f32 (n_vget_high_f32 V) 0 = neon_slice 3 0 V.
Proof. reflexivity. Qed.
Lemma merge_output : forall p k n O B,
 0 <= k -> 0 <= n ->
 FloatArray.full p k O ** FloatArray.full (p+k*4) n B |-- FloatArray.full p (k+n) (O++B).
Proof.
 intros p k n O B Hk Hn.
 pose proof (FloatArray.full_merge_to_full p k (k+n) O B ltac:(lia)) as H.
 replace (k+n-k) with n in H by lia. exact H.
Qed.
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
Print Assumptions append_neon.
Print Assumptions join_mul_block.
