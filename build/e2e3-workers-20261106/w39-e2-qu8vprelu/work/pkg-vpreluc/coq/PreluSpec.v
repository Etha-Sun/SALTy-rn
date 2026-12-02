(* Shared specification of qu8-vprelu / qu8-vpreluc / qu8-vrpreluc: per-element functions and their list lifts.
   Both kernels of each pair (AVX2 source, RVV target) are specified against these; the AVX2 proof converts through
   the per-lane theorems of LaneAll.v.  All lane functions are the unified-library ones (X86Base / RvvModel). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From PreluSpec Require Import FloatLane PreluLane LaneAll.
Import ListNotations.
Local Open Scope Z_scope.

(* clamp bounds: the kernels convert the int32 difference to float *)
Definition clampb (m zpo : Z) : Z := R.bits32 (fp32_of_Z (m - zpo)).

Definition prelu_elem (zpa zpb zpo : Z) (pm nm : fp32) (mn mx a b : Z) : Z :=
  rv_lane_vprelu zpa zpb (1262485504 - zpo) (R.bits32 pm) (R.bits32 nm) (clampb mn zpo) (clampb mx zpo) a b.
Definition preluc_elem (zpa sl zpo : Z) (pm nm : fp32) (mn mx a : Z) : Z :=
  rv_lane_vpreluc zpa sl (1262485504 - zpo) (R.bits32 pm) (R.bits32 nm) (clampb mn zpo) (clampb mx zpo) a.
Definition rpreluc_elem (zpa sl zpo : Z) (rpm nm : fp32) (mn mx a : Z) : Z :=
  rv_lane_vrpreluc zpa sl (1262485504 - zpo) (R.bits32 rpm) (R.bits32 nm) (clampb mn zpo) (clampb mx zpo) a.

Fixpoint prelu_list (zpa zpb zpo : Z) (pm nm : fp32) (mn mx : Z) (A B : list Z) : list Z :=
  match A, B with
  | a :: A', b :: B' => prelu_elem zpa zpb zpo pm nm mn mx a b :: prelu_list zpa zpb zpo pm nm mn mx A' B'
  | _, _ => nil
  end.
Fixpoint preluc_list (zpa sl zpo : Z) (pm nm : fp32) (mn mx : Z) (A : list Z) : list Z :=
  match A with
  | a :: A' => preluc_elem zpa sl zpo pm nm mn mx a :: preluc_list zpa sl zpo pm nm mn mx A'
  | nil => nil
  end.
Fixpoint rpreluc_list (zpa sl zpo : Z) (rpm nm : fp32) (mn mx : Z) (A : list Z) : list Z :=
  match A with
  | a :: A' => rpreluc_elem zpa sl zpo rpm nm mn mx a :: rpreluc_list zpa sl zpo rpm nm mn mx A'
  | nil => nil
  end.

(* every output element is a byte *)
Lemma rv_chain_range : forall Kz minb maxb accv scalev, 0 <= rv_chain Kz minb maxb accv scalev < 256.
Proof.
  intros. unfold rv_chain. rewrite rv_pack_u8_eq by apply sub_inr. unfold u8sat. lia.
Qed.
Lemma prelu_elem_range : forall zpa zpb zpo pm nm mn mx a b, 0 <= prelu_elem zpa zpb zpo pm nm mn mx a b < 256.
Proof. intros. apply rv_chain_range. Qed.
Lemma preluc_elem_range : forall zpa sl zpo pm nm mn mx a, 0 <= preluc_elem zpa sl zpo pm nm mn mx a < 256.
Proof. intros. apply rv_chain_range. Qed.
Lemma rpreluc_elem_range : forall zpa sl zpo pm nm mn mx a, 0 <= rpreluc_elem zpa sl zpo pm nm mn mx a < 256.
Proof. intros. apply rv_chain_range. Qed.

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

Lemma Zlength_preluc_list : forall zpa sl zpo pm nm mn mx A, Zlength (preluc_list zpa sl zpo pm nm mn mx A) = Zlength A.
Proof.
  intros zpa sl zpo pm nm mn mx A. induction A as [|a A IH]; [reflexivity|].
  cbn [preluc_list]. rewrite !Zlength_cons. rewrite IH. reflexivity.
Qed.
Lemma Znth_preluc_list : forall zpa sl zpo pm nm mn mx A j, 0 <= j < Zlength A ->
  Znth j (preluc_list zpa sl zpo pm nm mn mx A) 0 = preluc_elem zpa sl zpo pm nm mn mx (Znth j A 0).
Proof.
  intros zpa sl zpo pm nm mn mx A. induction A as [|a A IH]; intros j R.
  - rewrite Zlength_nil in R. lia.
  - cbn [preluc_list]. rewrite (Zlength_cons a A) in R.
    destruct (Z.eq_dec j 0) as [E | E].
    + subst j. rewrite !Znth0_cons. reflexivity.
    + rewrite !Znth_cons by lia. apply IH; lia.
Qed.
Lemma preluc_list_ext : forall zpa sl zpo pm nm mn mx A L,
  Zlength L = Zlength A ->
  (forall j, 0 <= j < Zlength A -> Znth j L 0 = preluc_elem zpa sl zpo pm nm mn mx (Znth j A 0)) ->
  L = preluc_list zpa sl zpo pm nm mn mx A.
Proof.
  intros zpa sl zpo pm nm mn mx A L HL H.
  apply (proj2 (list_eq_ext L _ 0)). split.
  - rewrite Zlength_preluc_list. assumption.
  - intros j Hj. rewrite Znth_preluc_list by lia. apply H. lia.
Qed.

Lemma Zlength_rpreluc_list : forall zpa sl zpo pm nm mn mx A, Zlength (rpreluc_list zpa sl zpo pm nm mn mx A) = Zlength A.
Proof.
  intros zpa sl zpo pm nm mn mx A. induction A as [|a A IH]; [reflexivity|].
  cbn [rpreluc_list]. rewrite !Zlength_cons. rewrite IH. reflexivity.
Qed.
Lemma Znth_rpreluc_list : forall zpa sl zpo pm nm mn mx A j, 0 <= j < Zlength A ->
  Znth j (rpreluc_list zpa sl zpo pm nm mn mx A) 0 = rpreluc_elem zpa sl zpo pm nm mn mx (Znth j A 0).
Proof.
  intros zpa sl zpo pm nm mn mx A. induction A as [|a A IH]; intros j R.
  - rewrite Zlength_nil in R. lia.
  - cbn [rpreluc_list]. rewrite (Zlength_cons a A) in R.
    destruct (Z.eq_dec j 0) as [E | E].
    + subst j. rewrite !Znth0_cons. reflexivity.
    + rewrite !Znth_cons by lia. apply IH; lia.
Qed.
Lemma rpreluc_list_ext : forall zpa sl zpo pm nm mn mx A L,
  Zlength L = Zlength A ->
  (forall j, 0 <= j < Zlength A -> Znth j L 0 = rpreluc_elem zpa sl zpo pm nm mn mx (Znth j A 0)) ->
  L = rpreluc_list zpa sl zpo pm nm mn mx A.
Proof.
  intros zpa sl zpo pm nm mn mx A L HL H.
  apply (proj2 (list_eq_ext L _ 0)). split.
  - rewrite Zlength_rpreluc_list. assumption.
  - intros j Hj. rewrite Znth_rpreluc_list by lia. apply H. lia.
Qed.
