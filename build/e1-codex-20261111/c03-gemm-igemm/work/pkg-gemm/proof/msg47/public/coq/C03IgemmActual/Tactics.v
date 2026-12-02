From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac opaque_leaves_rec l :=
 lazymatch l with
 | nil => idtac
 | cons (norm_asrt ?v) ?tail =>
   try (let cell := fresh "cell" in let H := fresh "Ecell" in
        remember v as cell eqn:H; clear H);
   opaque_leaves_rec tail
 end.
Ltac opaque_leaves :=
 match goal with |- ?P |-- ?Q =>
 let leaves := All_listasrts P in opaque_leaves_rec leaves end.
Lemma rvv_pull_through : forall A P q R : Assertion,
 (P |-- q ** R) -> (A ** P |-- q ** (A ** R)).
Proof.
 intros A P q R H. eapply derivable1_trans.
 - apply derivable1_sepcon_mono; [apply derivable1_refl | exact H].
 - rewrite (logic_equiv_sepcon_swap A q R). apply derivable1_refl.
Qed.
Ltac pull_cell q :=
 lazymatch goal with
 | |- q ** ?tail |-- _ => apply derivable1_refl
 | |- ?a ** q |-- _ => apply derivable1_sepcon_comm
 | |- ?a ** ?tail |-- _ => eapply rvv_pull_through; pull_cell q
 end.
Ltac fast_cancel :=
 lazymatch goal with
 | |- ?P |-- ?P => apply derivable1_refl
 | |- ?P |-- ?q ** ?Q =>
   eapply (derivable1_trans P (q ** _) (q ** Q));
   [pull_cell q | apply derivable1_sepcon_mono; [apply derivable1_refl | fast_cancel]]
 end.

Print Assumptions rvv_pull_through.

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

(* Uses the QCP array library's checked information-forgetting lemmas. *)
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope sac.
Ltac forget_arrays_checked :=
 repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[UIntArray.undef_full ?p ?n] =>
   multimatch P with context[UIntArray.full p n ?V] =>
    sep_apply (UIntArray.full_to_undef_full p n V) end end end
 |multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[FloatArray.undef_full ?p ?n] =>
   multimatch P with context[FloatArray.full p n ?V] =>
    sep_apply (FloatArray.full_to_undef_full p n V) end end end].


Ltac normalize_register_addresses := repeat multimatch goal with
 | |-context[RE_const (eval_addr_expr ?R) ?T] => progress rewrite (eval_addr R T) end.
Ltac only_pure Q := lazymatch Q with | coq_prop _ => idtac | andp ?A ?B => only_pure A;only_pure B end.
Ltac pure_checked := unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];lia.
Ltac cancel_checked := forget_arrays_checked;opaque_leaves;sepcon_assoc_change;fast_cancel.
Ltac structural_checked := lazymatch goal with |- _ |-- ?Q => first[
 only_pure Q;pure_checked
 |repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[pure_checked|cancel_checked]
 |cancel_checked] end.
