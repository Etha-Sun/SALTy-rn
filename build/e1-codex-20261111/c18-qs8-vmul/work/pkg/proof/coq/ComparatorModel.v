From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLibFacts.
Local Open Scope Z_scope.
Definition qs8_prefix_eq(A B:list Z)(k:Z) := forall j,0<=j<k ->Znth j A 0=Znth j B 0.
Definition qs8_cmp_result(r:Z)(A B:list Z) := (r=1 /\ A=B) \/(r=0 /\ A<>B).
Lemma qs8_prefix_zero : forall A B,qs8_prefix_eq A B 0.
Proof. unfold qs8_prefix_eq;intros;lia. Qed.
Lemma qs8_prefix_step : forall A B i,
 0<=i ->qs8_prefix_eq A B i ->Znth i A 0=Znth i B 0 ->qs8_prefix_eq A B(i+1).
Proof. unfold qs8_prefix_eq;intros A B i Hi Hp He j Hj. destruct(Z.eq_dec i j);[subst;assumption|apply Hp;lia]. Qed.
Lemma qs8_prefix_done : forall A B n i,
 Zlength A=n ->Zlength B=n ->n<=i ->qs8_prefix_eq A B i ->A=B.
Proof. intros. apply list_ext_Znth;[lia|intros;apply H2;lia]. Qed.
Lemma qs8_cmp_mismatch : forall A B i,
 Znth i A 0<>Znth i B 0 ->qs8_cmp_result 0 A B.
Proof. intros. unfold qs8_cmp_result. right. split;[reflexivity|congruence]. Qed.
Print Assumptions qs8_prefix_done.
Print Assumptions qs8_cmp_mismatch.
