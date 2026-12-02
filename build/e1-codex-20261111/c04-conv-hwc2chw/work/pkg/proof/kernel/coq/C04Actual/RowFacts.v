(* The existing row selector chooses the zero row above the input height. *)
From Coq Require Import ZArith Bool Lia.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma row_base_high : forall input zero h n row,
 h<=row -> row_base input zero h n row=zero.
Proof.
 intros; unfold row_base.
 assert (Htest:(h<=?row)=true) by (apply Z.leb_le; lia).
 rewrite Htest, Bool.orb_true_r; reflexivity.
Qed.
Print Assumptions row_base_high.
