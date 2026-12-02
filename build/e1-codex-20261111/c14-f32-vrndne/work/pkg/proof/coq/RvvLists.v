From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C14 Require Import RvvLane.
Local Open Scope Z_scope.
Import ListNotations.

Lemma rnd_values_zero : forall X, rnd_rvv_values 0 X = [].
Proof. reflexivity. Qed.

Lemma rnd_values_prefix : forall v n X, 0 <= v <= n ->
  rnd_rvv_values v (sublist 0 n X) = rnd_rvv_values v X.
Proof.
  intros v n X Hv. apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite !rnd_values_length by lia. reflexivity.
  - intros j Hj. rewrite rnd_values_length in Hj by lia.
    unfold rnd_rvv_values. rewrite !Znth_vgen by lia.
    rewrite Znth_sublist0 by lia. reflexivity.
Qed.

Lemma vsl_app_small : forall N vf n,
  vsl_ok N vf -> 0 < n <= N -> vsl_app vf n = n.
Proof.
  intros N vf n H Hn. specialize (H n ltac:(lia)).
  unfold vsetvl_rel in H. unfold vsl_app.
  destruct H as [[? ?] | [[? [? [? ?]]] | [? ?]]]; lia.
Qed.

Lemma rnd_values_append : forall k n X,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  rnd_rvv_values k X ++ rnd_rvv_values n (sublist k (Zlength X) X)
    = rnd_rvv_values (k+n) X.
Proof.
  intros k n X Hk Hn HX.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite Zlength_app, !rnd_values_length by lia. reflexivity.
  - intros j Hj. rewrite Zlength_app, !rnd_values_length in Hj by lia.
    destruct (Z_lt_dec j k).
    + rewrite app_Znth1 by (rewrite rnd_values_length by lia; lia).
      unfold rnd_rvv_values. rewrite !Znth_vgen by lia. reflexivity.
    + rewrite app_Znth2 by (rewrite rnd_values_length by lia; lia).
      rewrite rnd_values_length by lia.
      unfold rnd_rvv_values. rewrite !Znth_vgen by lia.
      rewrite Znth_sublist by lia. replace (j-k+k) with j by lia. reflexivity.
Qed.

Definition rnd_rvv_block vl X Tx Ta Tm Ti Tf Ty :=
  let V := rv_vle_f32_list vl X ++ Tx in
  let M := rv_vmsle_s32_list vl
             (rv_vand_vx_u32_list vl (rv_vreinterpret V) 2147483647 ++ Ta)
             1258291200 ++ Tm in
  let I := rv_vfcvt_x_f_list vl V ++ Ti in
  let F := rv_vfcvt_f_x_list vl I ++ Tf in
  rv_vse_f32_list vl (rv_vfsgnj_mu_list vl M V F ++ Ty).

Lemma Znth_vgen_tail : forall A n (g : Z -> A) T j d,
  0 <= j < n -> Znth j (vgen n g ++ T) d = g j.
Proof.
  intros A n g T j d Hj. rewrite app_Znth1.
  - rewrite Znth_vgen by assumption. reflexivity.
  - rewrite Zlength_vgen by lia. assumption.
Qed.

Theorem rvv_block_values : forall vl X Tx Ta Tm Ti Tf Ty,
  0 <= vl -> rnd_rvv_block vl X Tx Ta Tm Ti Tf Ty = rnd_rvv_values vl X.
Proof.
  intros vl X Tx Ta Tm Ti Tf Ty Hvl.
  unfold rnd_rvv_block, rnd_rvv_values, rv_vse_f32_list.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite !Zlength_vgen by lia. reflexivity.
  - intros j Hj. rewrite Zlength_vgen in Hj by lia.
    rewrite !Znth_vgen by lia.
    unfold rv_vfsgnj_mu_list, rv_vmsle_s32_list, rv_vand_vx_u32_list,
      rv_vfcvt_f_x_list, rv_vfcvt_x_f_list, rv_vle_f32_list,
      rv_vreinterpret, vmap1, vmap3.
    repeat rewrite Znth_vgen_tail by lia.
    unfold rnd_rvv_lane, rnd_mask. reflexivity.
Qed.

Print Assumptions rnd_values_append.
Print Assumptions rvv_block_values.
