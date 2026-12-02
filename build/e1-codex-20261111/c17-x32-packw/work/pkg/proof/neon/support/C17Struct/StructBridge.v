From Coq Require Import ZArith Strings.String.
From SimpleC.SL Require Import SeparationLogic.
From C17Neon Require Import StructLayout.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Lemma c17_struct2 : forall L:lvalue_expr,
 UndefStructPreduint32x2_t(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full (eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s"))) 2.
Proof. intros. unfold UndefStructPreduint32x2_t. rewrite eval_addr. entailer!. Qed.
Lemma c17_struct4 : forall L:lvalue_expr,
 UndefStructPreduint32x2x2_t(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full (eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s"))) 4.
Proof. intros. unfold UndefStructPreduint32x2x2_t. rewrite eval_addr. entailer!. Qed.
Print Assumptions c17_struct2.
Print Assumptions c17_struct4.
