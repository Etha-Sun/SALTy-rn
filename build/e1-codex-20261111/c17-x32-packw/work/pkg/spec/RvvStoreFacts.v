From Coq Require Import ZArith List Lia FunctionalExtensionality.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From X32Packw Require Import MainModel.
From C17Packw Require Export OutputArrayLoan.
Import ListNotations.
Local Open Scope Z_scope.

Lemma c17_input_values_nat_length : forall n F p,
  length(c17_input_values_nat n F p)=n.
Proof. induction n; intros; cbn; [reflexivity|f_equal; apply IHn]. Qed.

Lemma c17_input_values_nat_nth : forall n F p i,
  (i<n)%nat -> nth i (c17_input_values_nat n F p) 0=pw_get F(p+4*Z.of_nat i).
Proof.
  induction n as [|n IH]; intros F p i Hi; [lia|].
  destruct i as [|i].
  - cbn [c17_input_values_nat nth]. replace (p+4*Z.of_nat 0) with p by lia. reflexivity.
  - cbn [c17_input_values_nat nth]. rewrite IH by lia.
    unfold c17_remove. rewrite c17_get_remove by lia.
    rewrite Nat2Z.inj_succ. f_equal. lia.
Qed.

Lemma c17_input_values_reference : forall F p n, 0<=n ->
  c17_input_values F p n=pw_read_values F p n.
Proof.
  intros F p n Hn. unfold c17_input_values.
  apply (@list_eq_nth Z _ _ 0).
  - rewrite c17_input_values_nat_length.
    unfold pw_read_values. rewrite map_length,seq_length. reflexivity.
  - intros i Hi. rewrite c17_input_values_nat_length in Hi.
    pose proof (pw_read_values_nth F p n (Z.of_nat i) ltac:(lia)) as H.
    unfold Znth in H. rewrite Nat2Z.id in H.
    rewrite H. apply c17_input_values_nat_nth. assumption.
Qed.

Lemma c17_put_commute : forall O (p q a b:Z), p<>q ->
  pw_output_put (pw_output_put O p a) q b=
  pw_output_put (pw_output_put O q b) p a.
Proof.
  intros O p q a b H.
  apply functional_extensionality. intro z.
  unfold pw_output_put,pw_put.
  destruct (Z.eqb_spec z p); destruct (Z.eqb_spec z q); subst; try congruence; reflexivity.
Qed.

Lemma c17_write_one : forall O p a, c17_output_write O p 1 [a]=pw_output_put O p a.
Proof. reflexivity. Qed.
Lemma c17_write_two : forall O p a b,
  c17_output_write O p 2 [a;b]=pw_write_pair O p a b.
Proof.
  intros. change (pw_output_put (pw_output_put O (p+4) b) p a =
    pw_output_put (pw_output_put O p a) (p+4) b).
  symmetry. apply c17_put_commute. lia.
Qed.

Lemma c17_store_two : forall V,
  rv_vse_u32_list 2 V=[Znth 0 V 0;Znth 1 V 0].
Proof. reflexivity. Qed.
Lemma c17_load_store_two : forall L T,
  rv_vse_u32_list 2 (rv_vle_u32_list 2 L ++ T)=[Znth 0 L 0;Znth 1 L 0].
Proof. reflexivity. Qed.
Lemma c17_null_header_two : forall O p V,
  Znth 0 V 0=0 -> Znth 1 V 0=0 ->
  c17_output_write O p 2 (rv_vse_u32_list 2 V)=pw_write_pair O p 0 0.
Proof. intros. rewrite c17_store_two,H,H0. apply c17_write_two. Qed.

Print Assumptions c17_input_values_reference.
Print Assumptions c17_put_commute.
Print Assumptions c17_write_two.
Print Assumptions c17_null_header_two.
