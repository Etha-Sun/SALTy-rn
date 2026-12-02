(* min / doz case analysis for the unit proofs. *)
From Coq Require Import ZArith List Lia Bool.
From XtLib Require Import XtBaseE XtDefs.
Local Open Scope Z_scope.

Lemma xt_min_spec : forall a b, (b < a /\ xt_min a b = b) \/ (a <= b /\ xt_min a b = a).
Proof. intros. unfold xt_min. destruct (Z.ltb_spec b a); [left | right]; split; auto; lia. Qed.

Lemma xt_doz_spec : forall a b, (b < a /\ xt_doz a b = a - b) \/ (a <= b /\ xt_doz a b = 0).
Proof. intros. unfold xt_doz. destruct (Z.ltb_spec b a); [left | right]; split; auto; lia. Qed.

Ltac vc_min :=
  repeat match goal with
  | H : context [xt_min ?a ?b] |- _ =>
      let E := fresh "Hmin" in destruct (xt_min_spec a b) as [[? E] | [? E]]; rewrite E in *; clear E
  | |- context [xt_min ?a ?b] =>
      let E := fresh "Hmin" in destruct (xt_min_spec a b) as [[? E] | [? E]]; rewrite E in *; clear E
  end.

Ltac vc_doz :=
  repeat match goal with
  | H : context [xt_doz ?a ?b] |- _ =>
      let E := fresh "Hdoz" in destruct (xt_doz_spec a b) as [[? E] | [? E]]; rewrite E in *; clear E
  | |- context [xt_doz ?a ?b] =>
      let E := fresh "Hdoz" in destruct (xt_doz_spec a b) as [[? E] | [? E]]; rewrite E in *; clear E
  end.
