From Coq Require Import ZArith Lia.
From XtRvv Require Export NeonModel ObjectWindow.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

(* Every row actually used in the single-object input window has the same
   byte offset under the official signed-stride decoder and size_t arithmetic.
   In a one-row call the unused stride is intentionally unrestricted. *)
Lemma xt_effective_stride_row : forall W H S i,
  1<=W -> 1<=H -> 0<=S -> S mod 4=0 ->
  4*xt_nin W H S<=9223372036854775807 -> 0<=i<H ->
  i*rv_decode_ustride S=i*S.
Proof.
  intros W H S i HW HH HS Hmod Hspan Hi.
  destruct (Z.eq_dec H 1) as [E|E].
  - subst H. assert(i=0) by lia. subst i. ring.
  - pose proof (xt_used_input_stride_signed W H S HW ltac:(lia) HS Hmod Hspan) as Hsigned.
    rewrite rv_decode_ustride_low by assumption. reflexivity.
Qed.
Print Assumptions xt_effective_stride_row.
