From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C24 Require Import Model.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition sqrt_piece k n X := sqrt_values n (sublist k (Zlength X) X).
Lemma Znth_vgen_tail : forall A n (g:Z->A) T j d,
 0<=j<n -> Znth j (vgen n g ++ T) d=g j.
Proof. intros;rewrite app_Znth1;[rewrite Znth_vgen by lia;reflexivity|rewrite Zlength_vgen by lia;lia]. Qed.
Lemma rvv_sqrt_block : forall k n X Ta Tc,
 0<=k -> 0<=n -> k+n<=Zlength X ->
 rv_vse_f32_list n (rv_vfsqrt_list n
 (rv_vle_f32_list n (sublist k (Zlength X) X) ++ Ta) ++ Tc)=sqrt_piece k n X.
Proof.
 intros. unfold rv_vse_f32_list,rv_vfsqrt_list,vmap1,rv_vle_f32_list,sqrt_piece,sqrt_values.
 apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite !Zlength_vgen by lia;reflexivity.
 - intros j Hj. rewrite Zlength_vgen in Hj by lia.
   rewrite !Znth_vgen by lia. repeat rewrite Znth_vgen_tail by lia;reflexivity.
Qed.
Lemma neon_sqrt_lane : forall k total X A j,
 0<=k -> k+4<=Zlength X -> 0<=j<4 -> k+j<total ->
 sqrt_ok total X -> n_vld1q_f32_mix_rel k (some_all X) A ->
 of32(lane j (n_vsqrtq_f32 A))=
 Znth j (sqrt_piece k 4 X) (of32 0).
Proof.
 intros k total X A j Hk HX Hj Hjt Hok HA.
 apply ld1q_f32_mix_implies_old in HA;try lia. subst A.
 unfold sqrt_piece,sqrt_values. rewrite Znth_vgen by lia. rewrite Znth_sublist by lia.
 destruct Hok as[_ Hok]. destruct(Hok(j+k)ltac:(lia))as[Hn[Hs Hr]].
 unfold n_vsqrtq_f32,map1,lane,n_vld1q_f32,win_get.
 repeat rewrite Znth_ngen by lia. repeat rewrite Znth_sublist by lia.
 rewrite sqrt_lane_bridge by assumption;reflexivity.
Qed.
Lemma neon_store_slice : forall k l n total X A,
 0<=k -> 0<=l -> 0<=n -> l+n<=4 -> k+4<=Zlength X -> k+l+n<=total ->
 sqrt_ok total X -> n_vld1q_f32_mix_rel k (some_all X) A ->
 sublist l (l+n) (n_vst1q_f32(n_vsqrtq_f32 A))=sqrt_piece(k+l)n X.
Proof.
 intros. assert(HL:Zlength(n_vst1q_f32(n_vsqrtq_f32 A))=4)by(unfold n_vst1q_f32;apply Zlength_ngen;lia).
 apply(proj2(list_eq_ext _ _ (of32 0))). split.
 - rewrite Zlength_sublist by lia. unfold sqrt_piece. rewrite sqrt_values_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by lia.
   rewrite Znth_sublist by lia. unfold n_vst1q_f32. rewrite Znth_ngen by lia.
   rewrite(neon_sqrt_lane k total X A (j+l))by(try assumption;lia).
   unfold sqrt_piece,sqrt_values. rewrite !Znth_vgen by lia. rewrite !Znth_sublist by lia.
   replace(j+l+k)with(j+(k+l))by lia;reflexivity.
Qed.
Lemma store_low_slice : forall V,n_vst1_f32(n_vget_low_f32 V)=sublist 0 2(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_low_slice : forall V,n_vst1_lane_f32(n_vget_low_f32 V)0=sublist 0 1(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma store_lane_high_slice : forall V,n_vst1_lane_f32(n_vget_high_f32 V)0=sublist 2 3(n_vst1q_f32 V).
Proof. reflexivity. Qed.
Lemma join_sqrt_block : forall p k n X B,
 0<=k -> 0<=n -> k+n<=Zlength X -> B=sqrt_piece k n X ->
 FloatArray.full p k(sqrt_values k X) ** FloatArray.full(p+k*4)n B |--
 FloatArray.full p(k+n)(sqrt_values(k+n)X).
Proof.
 intros p k n X B Hk Hn HX HB. subst B;unfold sqrt_piece.
 pose proof(FloatArray.full_merge_to_full p k(k+n)(sqrt_values k X)
 (sqrt_values n(sublist k(Zlength X)X))ltac:(lia))as H.
 cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H.
 replace(k+n-k)with n in H by lia. rewrite sqrt_values_append in H by lia;exact H.
Qed.
Lemma aligned_tail_cases : forall batch,0<=batch<16 -> Z.rem batch 4=0 -> batch=0 \/ batch=4 \/ batch=8 \/ batch=12.
Proof. intros batch H Hr;pose proof(Z.quot_rem batch 4 ltac:(lia));lia. Qed.
