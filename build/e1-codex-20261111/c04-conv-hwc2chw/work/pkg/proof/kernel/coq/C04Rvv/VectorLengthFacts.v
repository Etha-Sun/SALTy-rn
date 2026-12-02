(* Prefix validity for the actual Bopt loop and every allowed vsetvl function. *)
From Coq Require Import ZArith Lia.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Lemma next_active_prefix : forall vmax avl vl,
 0<vmax ->0<avl ->vsetvl_rel vmax avl vl ->
 vl=vmax \/ avl-vl<=vl.
Proof. intros;unfold vsetvl_rel in *;lia. Qed.
Lemma selected_within_prefix : forall vmax vf avl valid,
 0<vmax ->0<avl ->vsl_ok vmax vf ->
 (valid=vmax \/ avl<=valid) ->vsl_app vf avl<=valid.
Proof. intros;pose proof (vsl_ok_bounds vmax vf avl H H1 H0);unfold vsl_app;lia. Qed.
Lemma next_selected_length : forall vmax vf avl,
 0<vmax ->0<avl ->vsl_ok vmax vf ->0<avl-vsl_app vf avl ->
 vsl_app vf (avl-vsl_app vf avl)<=vsl_app vf avl.
Proof.
 intros vmax vf avl Hmax Ha Hv Hnext.
 pose proof (vsetvl_rel_of_vsl vmax vf avl Hv Ha) as HR.
 pose proof (next_active_prefix vmax avl (vsl_app vf avl) Hmax Ha HR) as HP.
 pose proof (vsl_ok_bounds vmax vf (avl-vsl_app vf avl) Hmax Hv Hnext) as HB.
 unfold vsl_app in *;lia.
Qed.
Print Assumptions next_active_prefix.
Print Assumptions selected_within_prefix.
Print Assumptions next_selected_length.
