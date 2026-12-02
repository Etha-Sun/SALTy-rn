From Coq Require Import ZArith Strings.String Lia.
From SimpleC.SL Require Import SeparationLogic.
From C17Rvv512 Require Import StructLayout.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.
Lemma c17_alloc_vuint32m1_t: forall L:lvalue_expr,
 UndefStructPredvuint32m1_t(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full(eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s")))16.
Proof. intros. unfold UndefStructPredvuint32m1_t. rewrite eval_addr. entailer_with ltac:(lia). Qed.
Print Assumptions c17_alloc_vuint32m1_t.
Lemma c17_alloc_vuint32m2_t: forall L:lvalue_expr,
 UndefStructPredvuint32m2_t(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full(eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s")))32.
Proof. intros. unfold UndefStructPredvuint32m2_t. rewrite eval_addr. entailer_with ltac:(lia). Qed.
Print Assumptions c17_alloc_vuint32m2_t.
Lemma c17_alloc_vuint32m2x2_t: forall L:lvalue_expr,
 UndefStructPredvuint32m2x2_t(eval_addr_expr(RE_addr_of L)) |--
 UIntArray.undef_full(eval_addr_expr(RE_addr_of(LE_arrow_field(RE_addr_of L) "s")))64.
Proof. intros. unfold UndefStructPredvuint32m2x2_t. rewrite eval_addr. entailer_with ltac:(lia). Qed.
Print Assumptions c17_alloc_vuint32m2x2_t.
