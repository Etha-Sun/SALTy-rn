From Coq Require Import ZArith Lia List.
From Dwconv Require Export RvvFinishTactics.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
(* W22 gen_lists: after pure obligations, prove the frame for arbitrary register
   contents. Generalization is checked by Coq and introduces no assumption. *)
Ltac rvv_general_lists := repeat multimatch goal with
 | |-context[UIntArray.full _ _ ?xs]=>
 assert_fails(is_var xs);let v:=fresh "reg"in generalize xs;intro v end.
Ltac rvv_memory_spatial := rvv_general_lists;
 first[solve[source_return;source_borrow;source_simple_frame]
 |solve[source_return;source_simple_frame]
 |solve[source_borrow;source_simple_frame]
 |solve[source_simple_frame]].
Ltac rvv_memory_frame F P W D :=
 repeat progress rewrite <-logic_equiv_andp_assoc;
 apply _derivable1_andp_intros;
 [unfold derivable1,andp,coq_prop,truep;intros;kernel_pure F P W D
 |rvv_memory_spatial].
