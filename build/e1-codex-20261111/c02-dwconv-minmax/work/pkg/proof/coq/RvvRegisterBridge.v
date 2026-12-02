From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Dwconv Require Export ArrayLanes.
Local Open Scope Z_scope.
Lemma rb_vmap1_lane : forall f n A T j,0<=j<n ->
 Znth j(app(vmap1 f n A)T)0=f(Znth j A 0).
Proof. intros. rewrite Znth_app_l by(rewrite Zlength_vmap1 by lia;assumption).
 unfold vmap1;rewrite Znth_vgen by lia;reflexivity. Qed.
Lemma rb_vmap3_lane : forall f n A B C T j,0<=j<n ->
 Znth j(app(vmap3 f n A B C)T)0=f(Znth j A 0)(Znth j B 0)(Znth j C 0).
Proof. intros. rewrite Znth_app_l by(rewrite Zlength_vmap3 by lia;assumption).
 unfold vmap3;rewrite Znth_vgen by lia;reflexivity. Qed.
Definition rb_vector n B I0 K0 I1 K1 I2 K2 lo hi U0 U1 U2 U3 U4 :=
 app(rv_vfmin_vf_list n
  (app(rv_vfmax_vf_list n
   (app(rv_vfmacc_vv_list n
    (app(rv_vfmacc_vv_list n
     (app(rv_vfmacc_vv_list n B I0 K0)U0)I1 K1)U1)I2 K2)U2)lo)U3)hi)U4.
Lemma rb_vector_lane : forall n B I0 K0 I1 K1 I2 K2 lo hi U0 U1 U2 U3 U4 j,
 0<=j<n ->Znth j(rb_vector n B I0 K0 I1 K1 I2 K2 lo hi U0 U1 U2 U3 U4)0=
 rv_fmin(rv_fmax(rv_ffma(Znth j I2 0)(Znth j K2 0)
  (rv_ffma(Znth j I1 0)(Znth j K1 0)(rv_ffma(Znth j I0 0)(Znth j K0 0)(Znth j B 0))))lo)hi.
Proof. timeout 20 (
 intros;unfold rb_vector;
 unfold rv_vfmin_vf_list at 1;rewrite rb_vmap1_lane by lia;
 unfold rv_vfmax_vf_list at 1;rewrite rb_vmap1_lane by lia;
 do 3(unfold rv_vfmacc_vv_list at 1;rewrite rb_vmap3_lane by lia);reflexivity).
Qed.
Print Assumptions rb_vector_lane.
