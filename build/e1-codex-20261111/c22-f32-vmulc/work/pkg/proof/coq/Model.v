From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export Mem SeparationLogic.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition mul_values (n : Z) (X : list fp32) (b : fp32) : list fp32 :=
  vgen n (fun i => of32 (rv_fmul (bits32 (Znth i X (of32 0))) (bits32 b))).
Definition mul_related (n : Z) (X : list fp32) (b : fp32) (Y : list fp32) : Prop :=
  Zlength Y = n /\ forall i, 0 <= i < n ->
    nan_eqv (bits32 (Znth i Y (of32 0))) (rv_fmul (bits32 (Znth i X (of32 0))) (bits32 b)).

Lemma mul_values_length : forall n X b, 0 <= n -> Zlength (mul_values n X b) = n.
Proof. intros. unfold mul_values. apply Zlength_vgen. assumption. Qed.
Lemma mul_values_zero : forall X b, mul_values 0 X b = nil.
Proof. reflexivity. Qed.
Lemma mul_values_append : forall k n X b,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  mul_values k X b ++ mul_values n (sublist k (Zlength X) X) b = mul_values (k+n) X b.
Proof.
  intros k n X b Hk Hn HX.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite Zlength_app, !mul_values_length by lia. reflexivity.
  - intros j Hj. rewrite Zlength_app, !mul_values_length in Hj by lia.
    destruct (Z_lt_dec j k).
    + rewrite app_Znth1 by (rewrite mul_values_length by lia; lia).
      unfold mul_values. rewrite !Znth_vgen by lia. reflexivity.
    + rewrite app_Znth2 by (rewrite mul_values_length by lia; lia).
      rewrite mul_values_length by lia.
      unfold mul_values. rewrite !Znth_vgen by lia.
      rewrite Znth_sublist by lia. replace (j-k+k) with j by lia. reflexivity.
Qed.
Lemma vsl_app_small : forall N vf n,
  vsl_ok N vf -> 0 < n <= N -> vsl_app vf n = n.
Proof.
  intros N vf n H Hn. specialize (H n ltac:(lia)).
  unfold vsetvl_rel in H. unfold vsl_app.
  destruct H as [[? ?] | [[? [? [? ?]]] | [? ?]]]; lia.
Qed.
Lemma Znth_vgen_tail : forall A n (g : Z -> A) T j d,
  0 <= j < n -> Znth j (vgen n g ++ T) d = g j.
Proof.
  intros A n g T j d Hj. rewrite app_Znth1.
  - rewrite Znth_vgen by assumption. reflexivity.
  - rewrite Zlength_vgen by lia. assumption.
Qed.
Theorem rvv_block_values : forall vl X b T1 T2,
  0 <= vl ->
  rv_vse_f32_list vl (rv_vfmul_vf_list vl (rv_vle_f32_list vl X ++ T1) (bits32 b) ++ T2)
  = mul_values vl X b.
Proof.
  intros vl X b T1 T2 Hvl.
  unfold mul_values, rv_vse_f32_list.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite !Zlength_vgen by lia. reflexivity.
  - intros j Hj. rewrite Zlength_vgen in Hj by lia.
    rewrite !Znth_vgen by lia.
    unfold rv_vfmul_vf_list, rv_vle_f32_list, vmap1.
    repeat rewrite Znth_vgen_tail by lia. reflexivity.
Qed.
Lemma join_output_prefix : forall p k n X b,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  FloatArray.full p k (mul_values k X b) **
  FloatArray.full (p+k*4) n (mul_values n (sublist k (Zlength X) X) b)
  |-- FloatArray.full p (k+n) (mul_values (k+n) X b).
Proof.
  intros p k n X b Hk Hn HX.
  pose proof (FloatArray.full_merge_to_full p k (k+n)
    (mul_values k X b) (mul_values n (sublist k (Zlength X) X) b) ltac:(lia)) as Hmerge.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in Hmerge.
  replace (k+n-k) with n in Hmerge by lia.
  rewrite mul_values_append in Hmerge by lia. exact Hmerge.
Qed.
