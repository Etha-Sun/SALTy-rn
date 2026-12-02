(* Address membership suffices; get chooses the first matching cell. *)
From Coq Require Import ZArith List.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma present_of_address : forall F p,In p(map fst F)->present F p.
Proof.
 induction F as[|[q v]F IH];intros p HP;[contradiction|].
 unfold present;cbn[get];destruct(Z.eqb_spec p q)as[->|Hneq].
 - left;reflexivity.
 - right;apply IH;cbn in HP;destruct HP as[HE|HP];[congruence|assumption].
Qed.
Print Assumptions present_of_address.
