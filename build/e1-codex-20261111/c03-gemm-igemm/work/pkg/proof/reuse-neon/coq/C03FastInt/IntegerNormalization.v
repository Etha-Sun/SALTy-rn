From Coq Require Import ZArith Lia.
Local Open Scope Z_scope.
(* Backtracking visits each occurrence independently. A negative/unknown
   numerator must not prevent rewriting another known nonnegative quotient. *)
Ltac qcp_integer_normalize :=
 repeat rewrite Z.sub_diag in *;
 repeat rewrite Z.quot_0_l in * by lia;
 repeat rewrite Z.rem_0_l in * by lia;
 repeat multimatch goal with
 | H:context[Z.quot ?x ?b] |- _ => progress rewrite (Z.quot_div_nonneg x b) in H by lia
 | |-context[Z.quot ?x ?b] => progress rewrite (Z.quot_div_nonneg x b) by lia
 end;
 repeat multimatch goal with
 | H:context[Z.rem ?x ?b] |- _ => progress rewrite (Z.rem_mod_nonneg x b) in H by lia
 | |-context[Z.rem ?x ?b] => progress rewrite (Z.rem_mod_nonneg x b) by lia
 end;
 repeat rewrite Z.div_0_l in * by lia;
 repeat rewrite Z.mod_0_l in * by lia;
 repeat rewrite Z.mul_0_l in *;
 repeat rewrite Z.mul_0_r in *;
 repeat rewrite Z.mul_1_l in *;
 repeat rewrite Z.mul_1_r in *;
 repeat rewrite Z.add_0_l in *;
 repeat rewrite Z.add_0_r in *.
