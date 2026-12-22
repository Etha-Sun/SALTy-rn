(* RVV 1.0 vsetvl, e32m2, three-section model (VLMAX = N lanes):
   avl <= N => vl = avl;  N < avl < 2N => ceil(avl/2) <= vl <= N;  avl >= 2N => vl = N. *)
From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.

Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

Lemma vsetvl_pos : forall N avl vl, 0 < N -> 0 < avl -> vsetvl_rel N avl vl -> 1 <= vl.
Proof. intros N avl vl HN H H1. unfold vsetvl_rel in H1. lia. Qed.

Lemma vsetvl_le_N : forall N avl vl, 0 < avl -> vsetvl_rel N avl vl -> vl <= N.
Proof. intros N avl vl H H1. unfold vsetvl_rel in H1. lia. Qed.

Lemma vsetvl_le_avl : forall N avl vl, 0 < N -> 0 < avl -> vsetvl_rel N avl vl -> vl <= avl.
Proof. intros N avl vl HN H H1. unfold vsetvl_rel in H1. lia. Qed.
