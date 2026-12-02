From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C34 Require Import Model.
Local Open Scope Z_scope.
Import ListNotations.
Lemma cvt_values_zero : forall X zp sc, cvt_values 0 X zp sc = [].
Proof. reflexivity. Qed.
Lemma cvt_values_append : forall k n X zp sc,
  0 <= k -> 0 <= n -> k+n <= Zlength X ->
  cvt_values k X zp sc ++ cvt_values n (sublist k (Zlength X) X) zp sc
    = cvt_values (k+n) X zp sc.
Proof.
  intros k n X zp sc Hk Hn HX.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite Zlength_app, !cvt_values_length by lia. reflexivity.
  - intros j Hj. rewrite Zlength_app, !cvt_values_length in Hj by lia.
    destruct (Z_lt_dec j k).
    + rewrite app_Znth1 by (rewrite cvt_values_length by lia; lia).
      unfold cvt_values. rewrite !Znth_vgen by lia. reflexivity.
    + rewrite app_Znth2 by (rewrite cvt_values_length by lia; lia).
      rewrite cvt_values_length by lia.
      unfold cvt_values. rewrite !Znth_vgen by lia.
      rewrite Znth_sublist by lia. replace (j-k+k) with j by lia. reflexivity.
Qed.
Definition cvt_rvv_block vl X zp sc Tx Th Tf Ty :=
  let V := rv_vle_u8_list vl X ++ Tx in
  let H := rv_vwsubu8_16_list vl V zp ++ Th in
  let F := rv_vfwcvt_f_x_list vl H ++ Tf in
  rv_vse_f32_list vl (rv_vfmul_vf_list vl F (bits32 sc) ++ Ty).
Lemma Znth_vgen_tail : forall A n (g : Z -> A) T j d,
  0 <= j < n -> Znth j (vgen n g ++ T) d = g j.
Proof.
  intros A n g T j d Hj. rewrite app_Znth1.
  - rewrite Znth_vgen by assumption. reflexivity.
  - rewrite Zlength_vgen by lia. assumption.
Qed.
Theorem cvt_rvv_block_values : forall vl X zp sc Tx Th Tf Ty,
  0 <= vl -> cvt_rvv_block vl X zp sc Tx Th Tf Ty = cvt_values vl X zp sc.
Proof.
  intros vl X zp sc Tx Th Tf Ty Hvl.
  unfold cvt_rvv_block, cvt_values, rv_vse_f32_list.
  apply (proj2 (list_eq_ext _ _ (of32 0))). split.
  - rewrite !Zlength_vgen by lia. reflexivity.
  - intros j Hj. rewrite Zlength_vgen in Hj by lia.
    rewrite !Znth_vgen by lia.
    unfold rv_vfmul_vf_list, rv_vfwcvt_f_x_list, rv_vwsubu8_16_list, rv_vle_u8_list, vmap1.
    repeat rewrite Znth_vgen_tail by lia.
    unfold cvt_lane, cvt_int. reflexivity.
Qed.
Print Assumptions cvt_values_append.
Print Assumptions cvt_rvv_block_values.
