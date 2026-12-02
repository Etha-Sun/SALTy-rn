From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import IntLib Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
(* Reused verbatim from c01 KernelMachine, dependent only on standard IntLib. *)
Lemma u64_small : forall n,0<=n<=18446744073709551615 ->
 unsigned_last_nbits n 64=n.
Proof. intros;unfold unsigned_last_nbits;change (n mod 18446744073709551616=n);apply Z.mod_small;lia. Qed.
Ltac normalize_c_arithmetic :=
 repeat rewrite sizeof_float in *;
 repeat rewrite Z.sub_diag in *;
 repeat rewrite Z.quot_0_l in * by lia;
 repeat rewrite Z.div_0_l in * by lia;
 repeat rewrite Z.mod_0_l in * by lia;
 repeat rewrite Z.rem_0_l in * by lia;
 repeat rewrite Z.mul_0_l in *;
 repeat rewrite Z.mul_0_r in *;
 repeat rewrite Z.add_0_l in *;
 repeat rewrite Z.add_0_r in *;
 repeat multimatch goal with
 | H:context[Z.quot ?x ?b] |- _ => progress rewrite (Z.quot_div_nonneg x b) in H by lia
 | |-context[Z.quot ?x ?b] => progress rewrite (Z.quot_div_nonneg x b) by lia
 end;
 repeat multimatch goal with
 | H:context[Z.rem ?x ?b] |- _ => progress rewrite (Z.rem_mod_nonneg x b) in H by lia
 | |-context[Z.rem ?x ?b] => progress rewrite (Z.rem_mod_nonneg x b) by lia
 end;
 repeat multimatch goal with
 | H:context[unsigned_last_nbits ?x 64] |- _ => progress rewrite (u64_small x) in H by first[lia|nia]
 | |-context[unsigned_last_nbits ?x 64] => progress rewrite (u64_small x) by first[lia|nia]
 end.
Set Printing All.
Print Assumptions u64_small.
