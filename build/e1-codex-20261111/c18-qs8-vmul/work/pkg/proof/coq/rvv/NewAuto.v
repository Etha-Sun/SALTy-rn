From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Public Require Import Layout.
From Qs8Public Require Import Auto.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma c18_local_field : forall x tag fld,
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_const (eval_addr_expr (RE_addr_of (LE_var x))) (FET_alias tag)) fld)) =
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var x)) fld)).
Proof.
 intros. apply eval_addr_expr_congr. apply RE_addr_of_congr.
 apply LE_arrow_field_congr; [apply eval_addr | reflexivity].
Qed.
Ltac c18_layout :=
 unfold UndefStructPredvint8m2_t,UndefStructPredvint16m4_t,
 UndefStructPredvint32m8_t,UndefStructPredvfloat32m8_t in *;
 repeat rewrite c18_local_field in *.
Ltac c18_improved := intros; subst; c18_norm; subst; c18_layout;
 entailer!; c18_norm; subst; try congruence; try lia; try apply Zlength_nonneg; try reflexivity.
Print Assumptions c18_local_field.
