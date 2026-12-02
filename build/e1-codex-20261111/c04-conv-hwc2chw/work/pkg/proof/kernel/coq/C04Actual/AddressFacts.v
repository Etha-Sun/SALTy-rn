(* A directed, decreasing address normalization; no inverse-field axiom. *)
From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Lemma const_arrow_addr : forall R ty field,
 CNotation.eval_addr_expr (CNotation.RE_addr_of
   (CNotation.LE_arrow_field
     (CNotation.RE_const (CNotation.eval_addr_expr R) ty) field)) =
 CNotation.eval_addr_expr (CNotation.RE_addr_of
   (CNotation.LE_arrow_field R field)).
Proof.
 intros. apply CNotation.eval_addr_expr_congr.
 apply CNotation.RE_addr_of_congr.
 apply CNotation.LE_arrow_field_congr; [apply eval_addr|reflexivity].
Qed.
Print Assumptions const_arrow_addr.
