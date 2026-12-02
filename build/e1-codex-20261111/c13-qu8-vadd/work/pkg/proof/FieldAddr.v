From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.

(* Forward congruence only. In particular, this does not use the forbidden
   addr_of_arrow_field_inv axiom or assume that distinct fields are injective. *)
Lemma c13_field_eval : forall (R:rvalue_expr) (t:front_end_type) (F:string),
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr R) t) F)) =
 eval_addr_expr (RE_addr_of (LE_arrow_field R F)).
Proof.
 intros R t F. apply eval_addr_expr_congr. apply RE_addr_of_congr.
 apply LE_arrow_field_congr; [apply eval_addr | reflexivity].
Qed.
Print Assumptions c13_field_eval.
