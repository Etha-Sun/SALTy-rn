From Coq Require Import ZArith Lia.
From XtRvv Require Import NeonModel.
Local Open Scope Z_scope.

(* [VEKTO-C-031] Single-object input span, as ruled in MSG-11a-c11.
   The caller supplies the source-level object/provenance premise. The flat
   memory model records its numeric span; no intrinsic contract is changed. *)
Lemma xt_input_span_identity : forall W H S,
  0<=S -> S mod 4=0 ->
  4*xt_nin W H S=(H-1)*S+8*((W+1)/2).
Proof.
  intros W H S HS Hmod. unfold xt_nin.
  pose proof(Z.div_mod S 4 ltac:(lia)). nia.
Qed.
Lemma xt_used_input_stride_signed : forall W H S,
  1<=W -> 2<=H -> 0<=S -> S mod 4=0 ->
  4*xt_nin W H S<=9223372036854775807 ->
  0<=S<9223372036854775808.
Proof.
  intros W H S HW HH HS Hmod Hspan.
  rewrite xt_input_span_identity in Hspan by assumption.
  assert(Hw:1<=(W+1)/2) by (apply Z.div_le_lower_bound;lia).
  split;[assumption|]. nia.
Qed.
Lemma xt_high_stride_example_outside_object_domain :
  ~ (4*xt_nin 1 2 9223372036854775808<=9223372036854775807).
Proof. change (~(9223372036854775816<=9223372036854775807)). lia. Qed.
Print Assumptions xt_used_input_stride_signed.
Print Assumptions xt_high_stride_example_outside_object_domain.
