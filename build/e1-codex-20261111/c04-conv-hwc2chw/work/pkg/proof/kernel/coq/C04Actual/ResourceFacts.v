(* Direct resource facts over the existing read-only-map model. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model Memory DomainFacts.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma enrich_pure : forall (P Q R:Assertion),
 (P |-- Q) -> (Q && P |-- R) -> P |-- R.
Proof.
 intros P Q R HP HQ. eapply derivable1_trans.
 - apply _derivable1_andp_intros; [exact HP|apply derivable1_refl].
 - exact HQ.
Qed.
Lemma present_readable_one : forall F p, present F p -> readable F p 1.
Proof. intros; unfold readable; split; [lia|]. change (present F p /\ True); auto. Qed.
Lemma lend_mixed : forall F p n, readable F p n ->
 ro_data F |-- FloatArray.mixed_full p n (some_all (snapshot F p n)) ** loan_frame F p n.
Proof.
 intros. sep_apply (lend_array F p n H).
 sep_apply (FloatArray.full_to_mixed_full p n (snapshot F p n)).
 unfold some_all; cancel.
Qed.
Lemma return_mixed : forall F p n,
 loan_frame F p n ** FloatArray.mixed_full p n (some_all (snapshot F p n)) |-- ro_data F.
Proof.
 intros; unfold some_all.
 sep_apply (FloatArray.mixed_full_to_full p n (snapshot F p n)).
 sep_apply (return_array F p n). cancel.
Qed.
Print Assumptions enrich_pure.
Print Assumptions present_readable_one.
Print Assumptions lend_mixed.
Print Assumptions return_mixed.
