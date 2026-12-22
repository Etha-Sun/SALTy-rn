From Coq Require Import ZArith Lia.
From Coq Require Import String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma c27_field_eval : forall (L:lvalue_expr) (ty field:string),
  eval_addr_expr (RE_addr_of (LE_arrow_field
    (RE_const (eval_addr_expr (RE_addr_of L)) (FET_alias ty)) field)) =
  eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of L) field)).
Proof.
  intros. apply eval_addr_expr_congr. apply RE_addr_of_congr.
  apply LE_arrow_field_congr; [apply eval_addr | reflexivity].
Qed.
Ltac c27_fields := repeat rewrite c27_field_eval.
Ltac c27_offsets :=
  repeat match goal with
  | |- context[Z.quot (?p + ?k * 4 - ?p) 4] =>
      replace (Z.quot (p+k*4-p) 4) with k by
        (replace (p+k*4-p) with (k*4) by lia; rewrite Z.quot_mul by lia; reflexivity)
  | |- context[Z.rem (?p + ?k * 4 - ?p) 4] =>
      replace (Z.rem (p+k*4-p) 4) with 0 by
        (replace (p+k*4-p) with (k*4) by lia; rewrite Z.rem_mul by lia; reflexivity)
  end.
