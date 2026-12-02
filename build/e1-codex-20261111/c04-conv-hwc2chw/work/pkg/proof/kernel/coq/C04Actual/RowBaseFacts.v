(* The existing readable footprints bound every padded row base. *)
From Coq Require Import ZArith Bool Lia.
From C04Spec Require Import Model.
Local Open Scope Z_scope.
Lemma row_base_range : forall F input zero weights params h n top start finish cn row,
 input_domain F input zero weights params h n top start finish cn ->
 0<=row_base input zero h n row<2^64.
Proof.
 intros F input zero weights params h n top start finish cn row HD.
 unfold input_domain,footprint in HD;decompose [and] HD;clear HD.
 unfold row_base;destruct (Z.ltb_spec row 0);[cbv beta iota zeta delta [orb];split;nia|].
 destruct (Z.leb_spec h row);cbv beta iota zeta delta [orb];split;nia.
Qed.
Print Assumptions row_base_range.
