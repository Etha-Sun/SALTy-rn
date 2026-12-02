(* Use ordinary address equality instead of traversing whole assertions with
   rvalue-expression setoid rewriting. Only STANDARD congruence is used. *)
From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Lemma register_field_address : forall R T field,
 eval_addr_expr(RE_addr_of(LE_arrow_field(RE_const(eval_addr_expr R)T)field))=
 eval_addr_expr(RE_addr_of(LE_arrow_field R field)).
Proof.
 intros. apply eval_addr_expr_congr. apply RE_addr_of_congr.
 apply LE_arrow_field_congr;[apply eval_addr|reflexivity].
Qed.
Ltac normalize_register_fields := repeat multimatch goal with
 | |-context[eval_addr_expr(RE_addr_of(LE_arrow_field(RE_const(eval_addr_expr ?R)?T)?F))] =>
   progress rewrite(register_field_address R T F)
 end.
Set Printing All.
Print Assumptions register_field_address.
