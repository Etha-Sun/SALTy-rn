From Coq Require Import ZArith List Bool Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import DomainAudit RepairBridge ClampBridge FmaBridge RvvAccBridge ClampObsBridge.
From C03Gemm Require Import GemmModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition same_value (x y:fp32) : Prop := fp32_eq x y \/ (fp32_isNaN x /\ fp32_isNaN y).
Lemma nan_bits_view : forall x, NeonLib.isnan (bits32 x)=Binary.is_nan 24 128 x.
Proof.
  intros. rewrite (nan_views (bits32 x) (proj1 (NeonLib.bits32_range x))).
  rewrite (isnan_bit_view (bits32 x) (NeonLib.bits32_range x)),NeonLib.of32_bits32. reflexivity.
Qed.
Lemma zero_bits_view : forall x, NeonLib.iszero (bits32 x)=fp_iszero x.
Proof. intros. rewrite zero_view by apply NeonLib.bits32_range. now rewrite NeonLib.of32_bits32. Qed.
Theorem observation_is_c_value : forall x y,
  observed_bits (bits32 x) (bits32 y) -> same_value x y.
Proof.
  intros x y [E|[Z|N]].
  - apply (f_equal NeonLib.of32) in E. rewrite !NeonLib.of32_bits32 in E. subst y.
    unfold same_value,fp32_eq,fp32_compare. rewrite bcompare_self.
    destruct (Binary.is_nan 24 128 x) eqn:N; [right;split;exact N|left;reflexivity].
  - apply andb_true_iff in Z. rewrite !zero_bits_view in Z. destruct Z as [Zx Zy].
    destruct x; try discriminate Zx; destruct y; try discriminate Zy.
    left. reflexivity.
  - apply andb_true_iff in N. rewrite !nan_bits_view in N. right. exact N.
Qed.
Theorem results_agree : forall k col A W lo hi x y,
  observed_bits (bits32 x) (result k col A W lo hi) ->
  observed_bits (bits32 y) (result k col A W lo hi) -> same_value x y.
Proof.
  intros. apply observation_is_c_value.
  eapply observed_trans; [apply NeonLib.bits32_range|apply result_range|apply NeonLib.bits32_range|exact H|].
  now apply observed_sym.
Qed.
Theorem rows_agree : forall mr n k A W L R lo hi,
  rows_ok mr n k A W L lo hi -> rows_ok mr n k A W R lo hi ->
  forall r col, 0<=r<mr -> 0<=col<n ->
  same_value (Znth col (Znth r L []) (of32 0)) (Znth col (Znth r R []) (of32 0)).
Proof.
  intros mr n k A W L R lo hi [_ HL] [_ HR] r col Hr Hcol.
  destruct (HL r Hr) as [_ OL]. destruct (HR r Hr) as [_ OR].
  apply (results_agree k col (Znth r A []) W lo hi); [exact (OL col Hcol)|exact (OR col Hcol)].
Qed.
Set Printing All.
Print Assumptions nan_bits_view.
Print Assumptions zero_bits_view.
Print Assumptions observation_is_c_value.
Print Assumptions results_agree.
Print Assumptions rows_agree.
