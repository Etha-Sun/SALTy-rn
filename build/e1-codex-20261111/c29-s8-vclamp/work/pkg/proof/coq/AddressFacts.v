From Coq Require Import ZArith String.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Lemma c29_local_field : forall (name typ field : string),
 eval_addr_expr (RE_addr_of (LE_arrow_field
  (RE_const (eval_addr_expr (RE_addr_of (LE_var name))) (FET_alias typ)) field)) =
 eval_addr_expr (RE_addr_of (LE_arrow_field (RE_addr_of (LE_var name)) field)).
Proof. intros. rewrite eval_addr at 1. reflexivity. Qed.
Print Assumptions c29_local_field.
Local Open Scope sac.
Lemma c29_char_undef_address : forall p q n m,
 p = q -> n = m -> CharArray.undef_full p n |-- CharArray.undef_full q m.
Proof. intros;subst;entailer!. Qed.
