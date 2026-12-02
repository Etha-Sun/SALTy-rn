From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C21 Require Import Model FloatComm.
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
Lemma mul_lane_bridge : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul (bits32 x) (bits32 y) = rv_fmul (bits32 x) (bits32 y).
Proof.
 intros x y Hx Hy Hr.
 rewrite nl_fmul_nonnan by (rewrite ?NeonLib.of32_bits32; assumption).
 rewrite !NeonLib.of32_bits32.
 pose proof (fp32_mul_nan_eqv x y) as H. destruct H as [H|[H H']]; auto.
 rewrite <- nan_tests_same in H by (pose proof (RvvModel.bits32_range (fp32_mul x y));lia).
 change (isnan (bits32 (fp32_mul x y)) = true) in H.
 rewrite Hr in H; discriminate.
Qed.
Lemma mul_lane_swap : forall x y,
 isnan(bits32 x)=false -> isnan(bits32 y)=false ->
 isnan(bits32(fp32_mul x y))=false ->
 nl_fmul (bits32 y) (bits32 x) = rv_fmul (bits32 x) (bits32 y).
Proof.
 intros x y Hx Hy Hr.
 assert (Hr' : isnan(bits32(fp32_mul y x))=false).
 { rewrite qs8_fp32_mul_comm; exact Hr. }
 rewrite <- (mul_lane_bridge x y Hx Hy Hr).
 rewrite !nl_fmul_nonnan by (rewrite ?NeonLib.of32_bits32; assumption).
 rewrite !NeonLib.of32_bits32, qs8_fp32_mul_comm. reflexivity.
Qed.
Lemma neon_mul_lane : forall k total X Y A B R j,
 0<=k -> k+4<=Zlength X -> k+4<=Zlength Y ->
 0<=j<4 -> k+j<total -> mul_ok total X Y ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B ->
 n_vmulq_f32_rel A B R ->
 of32(lane j R) = Znth j (mul_values 4 (sublist k (Zlength X) X) (sublist k (Zlength Y) Y)) (of32 0).
Proof.
 intros k total X Y A B R j Hk HX HY Hj Hjt Hok HA HB HR.
 apply ld1q_f32_mix_implies_old in HA; try lia.
 apply ld1q_f32_mix_implies_old in HB; try lia.
 subst A B. apply n_vmulq_f32_rel_iff in HR.
 unfold mul_values. rewrite Znth_vgen by lia. rewrite !Znth_sublist by lia.
 destruct Hok as [_ [_ Hok]].
 destruct (Hok (j+k) ltac:(lia)) as [Hx [Hy Hr]].
 destruct HR as [HR|HR];subst R;
 unfold n_vmulq_f32,map2,lane,n_vld1q_f32,win_get;
 repeat rewrite Znth_ngen by lia;
 repeat rewrite Znth_sublist by lia;
 [rewrite mul_lane_bridge by assumption|rewrite mul_lane_swap by assumption];reflexivity.
Qed.
Print Assumptions mul_lane_bridge.
Print Assumptions neon_mul_lane.
