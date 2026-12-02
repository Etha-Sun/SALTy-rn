From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma register_field_address : forall R T s,
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr R) T) s)) =
 eval_addr_expr (RE_addr_of (LE_arrow_field R s)).
Proof.
 intros. apply eval_addr_expr_congr. apply RE_addr_of_congr.
 apply LE_arrow_field_congr; [apply eval_addr | reflexivity].
Qed.
Print Assumptions register_field_address.

Ltac register_addresses :=
 repeat multimatch goal with
 | |-context[eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr ?R) ?T) ?s))] =>
   rewrite (register_field_address R T s)
 end.
