From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C20 Require Import Model.
Import ListNotations.
Local Open Scope Z_scope.
Lemma nan_tests_same : forall z, 0 <= z -> isnan z = isnan32 z.
Proof.
 intros z Hz. assert (H : isnan z = true <-> isnan32 z = true).
 { rewrite isnan32_fields by exact Hz. unfold isnan,fexp,fman.
   rewrite andb_true_iff, negb_true_iff, Z.eqb_eq, Z.eqb_neq.
   pose proof (Z.mod_pos_bound z 8388608 ltac:(lia));lia. }
 destruct (isnan z); destruct (isnan32 z); intuition congruence.
Qed.
Lemma sub_lane_bridge : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_sub x y))=false ->
 nl_fsub (bits32 x) (bits32 y) = rv_fsub (bits32 x) (bits32 y).
Proof.
 intros x y Hx Hy Hr.
 unfold nl_fsub; rewrite nl_fbin_nonnan by (rewrite ?NeonLib.of32_bits32; assumption).
 rewrite !NeonLib.of32_bits32.
 pose proof (fp32_sub_nan_eqv x y) as H. destruct H as [H|[H H']]; auto.
 rewrite <- nan_tests_same in H by (pose proof (RvvModel.bits32_range (fp32_sub x y));lia).
 change (isnan (bits32 (fp32_sub x y)) = true) in H.
 rewrite Hr in H; discriminate.
Qed.
Lemma neon_sub_lane : forall k total X Y A B R j,
 0<=k -> k+4<=Zlength X -> k+4<=Zlength Y ->
 0<=j<4 -> k+j<total -> sub_ok total X Y ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B ->
 R = n_vsubq_f32 A B ->
 of32(lane j R) = Znth j (sub_values 4 (sublist k (Zlength X) X) (sublist k (Zlength Y) Y)) (of32 0).
Proof.
 intros k total X Y A B R j Hk HX HY Hj Hjt Hok HA HB HR.
 apply ld1q_f32_mix_implies_old in HA; try lia.
 apply ld1q_f32_mix_implies_old in HB; try lia.
 subst A B. subst R.
 unfold sub_values. rewrite Znth_vgen by lia. rewrite !Znth_sublist by lia.
 destruct Hok as [_ [_ Hok]].
 destruct (Hok (j+k) ltac:(lia)) as [Hx [Hy Hr]].
 
 unfold n_vsubq_f32,map2,lane,n_vld1q_f32,win_get;
 repeat rewrite Znth_ngen by lia;
 repeat rewrite Znth_sublist by lia;
 rewrite sub_lane_bridge by assumption;reflexivity.
Qed.
Print Assumptions sub_lane_bridge.
Print Assumptions neon_sub_lane.
