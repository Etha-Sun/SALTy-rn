From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C22 Require Import Model Numeric.
Local Open Scope Z_scope.
Lemma nl_mul_range : forall x y,
  0 <= x < 4294967296 -> 0 <= y < 4294967296 -> 0 <= nl_fmul x y < 4294967296.
Proof.
 intros x y Hx Hy. unfold nl_fmul, nl_fbin, nl_procnan.
 destruct (issnan x); [apply quiet_range;assumption|].
 destruct (issnan y); [apply quiet_range;assumption|].
 destruct (isnan x); [assumption|]. destruct (isnan y); [assumption|].
 destruct (isnan (bits32 (fp32_mul (of32 x) (of32 y)))) ; [unfold DEFNAN;lia|apply bits32_range].
Qed.
Definition neon_slice (n off : Z) (V : list Z) : list fp32 :=
  ngen n (fun j => of32 (lane (off+j) V)).
Lemma slice_length : forall n off V, 0 <= n -> Zlength (neon_slice n off V) = n.
Proof. intros. apply Zlength_ngen;assumption. Qed.
Lemma active_lane : forall X B R V k j d,
  Zlength B = 1 -> 0 <= k -> 0 <= j < 4 -> k+j < Zlength X ->
  n_vld1q_f32_mix_rel k (some_pre X 3) R -> n_vmulq_f32_rel R (n_vld1q_dup_f32 B) V ->
  nan_eqv (bits32 (of32 (lane j V))) (rv_fmul (bits32 (Znth (k+j) X (of32 0))) (bits32 (Znth 0 B d))).
Proof.
 intros X B R V k j d HB Hk Hj HX HL HM.
 assert (HR : lane j R = bits32 (Znth (k+j) X (of32 0))).
 { eapply ld1q_f32_mix_lane; [exact Hj| |exact HL].
   rewrite (Znth_some_pre X 3 (Zlength X) (k+j) (of32 0)) by lia.
   assert (E : k+j <? Zlength X = true) by (apply Z.ltb_lt;lia). rewrite E. reflexivity. }
 assert (HD : lane j (n_vld1q_dup_f32 B) = bits32 (Znth 0 B d)).
 { unfold lane, n_vld1q_dup_f32, rep. rewrite Znth_ngen by lia.
   rewrite (Znth_indep B 0 (of32 0) d) by lia. reflexivity. }
 apply n_vmulq_f32_rel_iff in HM. destruct HM as [-> | ->];
 unfold n_vmulq_f32, map2; unfold lane at 1; rewrite Znth_ngen by lia;
 rewrite HR, HD;
 rewrite bits32_of32 by (apply nl_mul_range;apply bits32_range).
 - eapply nan_eqv_trans; [apply neon_mul_qcp; apply bits32_range|].
   rewrite !of32_bits32. apply fp32_mul_nan_eqv.
 - eapply nan_eqv_trans; [apply neon_mul_qcp; apply bits32_range|].
   rewrite !of32_bits32, Numeric.fp32_mul_comm. apply fp32_mul_nan_eqv.
Qed.
Lemma append_neon : forall k n X B R V Y d,
  Zlength B = 1 -> 0 <= k -> 0 <= n <= 4 -> k+n <= Zlength X ->
  mul_related k X (Znth 0 B d) Y ->
  n_vld1q_f32_mix_rel k (some_pre X 3) R -> n_vmulq_f32_rel R (n_vld1q_dup_f32 B) V ->
  mul_related (k+n) X (Znth 0 B d) (Y ++ neon_slice n 0 V).
Proof.
 intros k n X B R V Y d HB Hk Hn HX [HY HP] HL HM.
 split; [rewrite Zlength_app,slice_length by lia;lia|].
 intros i Hi. destruct (Z_lt_dec i k).
 - rewrite app_Znth1 by lia. apply HP;lia.
 - rewrite app_Znth2 by lia. rewrite HY.
   unfold neon_slice. rewrite Znth_ngen by lia.
   replace (0+(i-k)) with (i-k) by lia.
   replace i with (k+(i-k)) at 2 by lia.
   apply active_lane with (R:=R);auto;lia.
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
Lemma related_zero : forall X b, mul_related 0 X b nil.
Proof. intros. split;[reflexivity|intros;lia]. Qed.
Lemma aligned_step : forall b, 16 <= b -> Z.rem b 4 = 0 ->
 Z.quot (b-16) 4 = Z.quot b 4-4 /\ Z.rem (b-16) 4 = 0.
Proof.
 intros b Hb Hr. pose proof (Z.quot_rem b 4 ltac:(lia)).
 replace (b-16) with ((Z.quot b 4-4)*4) by lia.
 rewrite Z.quot_mul, Z.rem_mul by lia. split;reflexivity.
Qed.
