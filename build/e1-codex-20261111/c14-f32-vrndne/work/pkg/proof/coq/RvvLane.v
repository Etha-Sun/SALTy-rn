From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export FloatLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition rnd_mask (u : Z) : Z :=
  b2z (s32 (rv_and32 u 2147483647) <=? s32 1258291200).
Definition rnd_rvv_lane (u : Z) : Z :=
  if rnd_mask u =? 0 then u else
    Z.lor (Z.land (rv_fcvt_f_x (rv_fcvt_x_f u)) 2147483647)
          (Z.land u 2147483648).
Definition rnd_rvv_values (n : Z) (X : list fp32) : list fp32 :=
  vgen n (fun j => of32 (rnd_rvv_lane (bits32 (Znth j X (of32 0))))).

Lemma vmap1_tail_lane : forall f vl A T j,
  0 <= j < vl ->
  Znth j (vmap1 f vl A ++ T) 0 = f (Znth j A 0).
Proof.
  intros. rewrite app_Znth1.
  - unfold vmap1. rewrite Znth_vgen by assumption. reflexivity.
  - unfold vmap1. rewrite Zlength_vgen by lia. assumption.
Qed.

Theorem rvv_pipeline_active : forall vl X Ta Tm Ti Tf j,
  0 <= j < vl ->
  Znth j
    (rv_vfsgnj_mu_list vl
      (rv_vmsle_s32_list vl (rv_vand_vx_u32_list vl X 2147483647 ++ Ta)
         1258291200 ++ Tm)
      X
      (rv_vfcvt_f_x_list vl (rv_vfcvt_x_f_list vl X ++ Ti) ++ Tf)) 0
  = rnd_rvv_lane (Znth j X 0).
Proof.
  intros vl X Ta Tm Ti Tf j Hj.
  unfold rv_vfsgnj_mu_list, vmap3. rewrite Znth_vgen by assumption.
  unfold rv_vmsle_s32_list, rv_vand_vx_u32_list,
         rv_vfcvt_f_x_list, rv_vfcvt_x_f_list.
  repeat rewrite vmap1_tail_lane by assumption.
  reflexivity.
Qed.

Lemma rnd_values_length : forall n X, 0 <= n ->
  Zlength (rnd_rvv_values n X) = n.
Proof. intros. unfold rnd_rvv_values. apply Zlength_vgen. assumption. Qed.

Print Assumptions rvv_pipeline_active.
