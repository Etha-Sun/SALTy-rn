(* Shared specification of qs8-vprelu: per-element function and its list lift.  Both kernels (AVX2, RVV)
   are specified against prelu_list; the x86 proof converts through prelu_core_x86_rvv. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import PreluCore.
Import ListNotations.
Local Open Scope Z_scope.

Definition prelu_elem (zpa zpb zpo : Z) (pm nm : fp32) (mn mx a b : Z) : Z :=
  prelu_core rvv_fmax rvv_fmin zpa zpb zpo pm nm mn mx a b.

Fixpoint prelu_list (zpa zpb zpo : Z) (pm nm : fp32) (mn mx : Z) (A B : list Z) : list Z :=
  match A, B with
  | a :: A', b :: B' => prelu_elem zpa zpb zpo pm nm mn mx a b :: prelu_list zpa zpb zpo pm nm mn mx A' B'
  | _, _ => nil
  end.

From AUXLib Require Import int_auto Axioms Feq Idents.

Lemma Zlength_prelu_list : forall zpa zpb zpo pm nm mn mx A B,
  Zlength A = Zlength B -> Zlength (prelu_list zpa zpb zpo pm nm mn mx A B) = Zlength A.
Proof.
  intros zpa zpb zpo pm nm mn mx A. induction A as [|a A IH]; intros [|b B] H;
    try (rewrite ?Zlength_cons, ?Zlength_nil in H; try pose proof (Zlength_nonneg B); try pose proof (Zlength_nonneg A); lia).
  - reflexivity.
  - cbn [prelu_list]. rewrite ?Zlength_cons in H. rewrite ?Zlength_cons. rewrite IH by lia. reflexivity.
Qed.

Lemma Znth_prelu_list : forall zpa zpb zpo pm nm mn mx A B j,
  Zlength A = Zlength B -> 0 <= j < Zlength A ->
  Znth j (prelu_list zpa zpb zpo pm nm mn mx A B) 0 =
  prelu_elem zpa zpb zpo pm nm mn mx (Znth j A 0) (Znth j B 0).
Proof.
  intros zpa zpb zpo pm nm mn mx A. induction A as [|a A IH]; intros [|b B] j H R;
    try (rewrite ?Zlength_cons, ?Zlength_nil in H; try pose proof (Zlength_nonneg B); try pose proof (Zlength_nonneg A); lia).
  - rewrite Zlength_nil in R. lia.
  - cbn [prelu_list]. rewrite (Zlength_cons a A) in R. rewrite (Zlength_cons a A), (Zlength_cons b B) in H.
    destruct (Z.eq_dec j 0) as [E | E].
    + subst j. rewrite !Znth0_cons. reflexivity.
    + rewrite !Znth_cons by lia. apply IH; lia.
Qed.

Lemma prelu_list_ext : forall zpa zpb zpo pm nm mn mx A B L,
  Zlength A = Zlength B -> Zlength L = Zlength A ->
  (forall j, 0 <= j < Zlength A ->
     Znth j L 0 = prelu_elem zpa zpb zpo pm nm mn mx (Znth j A 0) (Znth j B 0)) ->
  L = prelu_list zpa zpb zpo pm nm mn mx A B.
Proof.
  intros zpa zpb zpo pm nm mn mx A B L HAB HL H.
  apply (proj2 (list_eq_ext L _ 0)). split.
  - rewrite Zlength_prelu_list by assumption. assumption.
  - intros j Hj. rewrite Znth_prelu_list by lia. apply H. lia.
Qed.
