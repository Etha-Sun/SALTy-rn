From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C23 Require Import Model.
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
Lemma fp32_div_nan_l : forall x y,
  Binary.is_nan 24 128 x = true -> Binary.is_nan 24 128 (fp32_div x y) = true.
Proof.
  intros x y H. destruct x; simpl in H; try discriminate.
  destruct y; reflexivity.
Qed.
Lemma fp32_div_nan_r : forall x y,
  Binary.is_nan 24 128 y = true -> Binary.is_nan 24 128 (fp32_div x y) = true.
Proof.
  intros x y H. destruct y; simpl in H; try discriminate.
  destruct x; reflexivity.
Qed.
Lemma isnan_equiv : forall z, 0 <= z < 4294967296 -> isnan32 z = isnan z.
Proof. intros. unfold isnan32. apply isnan_arith; assumption. Qed.
Lemma neon_div_qcp : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 ->
  nan_eqv (nl_fdiv x y) (bits32 (fp32_div (of32 x) (of32 y))).
Proof.
  intros x y Hx Hy. unfold nl_fdiv, nl_fbin, nl_procnan.
  assert (Nx : isnan x = true -> isnan32 (bits32 (fp32_div (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_div_nan_l. apply nan_of32; lia || assumption. }
  assert (Ny : isnan y = true -> isnan32 (bits32 (fp32_div (of32 x) (of32 y))) = true).
  { intros H. apply nan_bits_isnan32. apply fp32_div_nan_r. apply nan_of32; lia || assumption. }
  destruct (issnan x) eqn:Sx.
  - unfold issnan in Sx. apply andb_true_iff in Sx. destruct Sx as [Nx' _].
    right. split; [rewrite isnan_equiv; [apply isnan_quiet; assumption | ] | apply Nx; auto].
    unfold quiet. destruct (fman x <? 4194304) eqn:E; [|exact Hx].
    apply Z.ltb_lt in E. unfold fman in E.
    pose proof (Z.div_mod x 8388608 ltac:(lia)).
    apply isnan_fields in Nx'. destruct Nx' as [He Hm].
    pose proof (Z.mod_pos_bound x 8388608 ltac:(lia)).
    pose proof (Z.mod_pos_bound (x/8388608) 256 ltac:(lia)).
    split; [lia|].
    assert (x/8388608 < 512) by lia. lia.
  - destruct (issnan y) eqn:Sy.
    + unfold issnan in Sy. apply andb_true_iff in Sy. destruct Sy as [Ny' _].
      right. split; [|apply Ny;auto].
      (* Convert the quieted payload through the field-based NaN predicate. *)
      apply (proj2 (isnan32_fields (quiet y) ltac:(unfold quiet; destruct (fman y <? 4194304); lia))).
      pose proof (isnan_quiet y Hy Ny') as Q. apply isnan_fields in Q. destruct Q as [He Hm].
      split; [exact He|]. pose proof (Z.mod_pos_bound (quiet y) 8388608 ltac:(lia)); lia.
    + destruct (isnan x) eqn:Ex.
      * right; split; [rewrite isnan_equiv by assumption; assumption | apply Nx; auto].
      * destruct (isnan y) eqn:Ey.
        -- right; split; [rewrite isnan_equiv by assumption; assumption | apply Ny; auto].
        -- destruct (isnan (bits32 (fp32_div (of32 x) (of32 y)))) eqn:Er.
           ++ right; split; [reflexivity|rewrite isnan_equiv by apply bits32_range; assumption].
           ++ left; reflexivity.
Qed.

Lemma nl_div_range : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 -> 0 <= nl_fdiv x y < 4294967296.
Proof.
 intros x y Hx Hy. unfold nl_fdiv, nl_fbin, nl_procnan.
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan x); [assumption|]. destruct (isnan y); [assumption|].
 destruct (isnan (bits32 (fp32_div (of32 x) (of32 y)))) ; [unfold DEFNAN;lia|apply bits32_range].
Qed.
Lemma neon_div_lane : forall k X Y A B R j,
 0<=k -> k+4<=Zlength X -> k+4<=Zlength Y -> 0<=j<4 ->
 n_vld1q_f32_mix_rel k (some_all X) A ->
 n_vld1q_f32_mix_rel k (some_all Y) B ->
 R = n_vdivq_f32 A B ->
 nan_eqv (bits32 (of32 (lane j R)))
   (rv_fdiv (bits32 (Znth (k+j) X (of32 0))) (bits32 (Znth (k+j) Y (of32 0)))).
Proof.
 intros k X Y A B R j Hk HX HY Hj HA HB HR.
 apply ld1q_f32_mix_implies_old in HA; try lia.
 apply ld1q_f32_mix_implies_old in HB; try lia.
 subst A B R.
 unfold n_vdivq_f32,map2,lane,n_vld1q_f32,win_get;
 repeat rewrite Znth_ngen by lia;
 repeat rewrite Znth_sublist by lia.
 rewrite bits32_of32 by (apply nl_div_range;apply bits32_range).
 eapply nan_eqv_trans; [apply neon_div_qcp; apply bits32_range|].
 rewrite !of32_bits32. replace (j+k) with (k+j) by lia. apply fp32_div_nan_eqv.
Qed.
Print Assumptions neon_div_lane.
