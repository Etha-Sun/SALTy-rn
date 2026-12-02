(* Diagnostic only: the approved address axioms admit a model in which the
   complete original comparator Require has no witness. No ABI premise is
   added to the kernel or to its proof. *)
From Coq Require Import ZArith String List.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib CNotation.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From C04Diagnostic Require Import Consistency.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.
Definition min_expr p := RE_addr_of
 (LE_dot_field (LE_arrow_field (RE_const p (FET_alias "xnn_f32_minmax_params")) "scalar") "min").
Definition max_expr p := RE_addr_of
 (LE_dot_field (LE_arrow_field (RE_const p (FET_alias "xnn_f32_minmax_params")) "scalar") "max").
Lemma actual_min_expr : forall p,
 eval_addr_expr(min_expr p)=&(p # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min").
Proof. reflexivity. Qed.
Lemma actual_max_expr : forall p,
 eval_addr_expr(max_expr p)=&(p # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max").
Proof. reflexivity. Qed.
Definition original_pure_require (E:rvalue_expr -> Z) vmax vf F W input zero weights output params :=
 vsl_ok vmax vf /\ F=witness_memory /\ input=witness_input /\ zero=witness_zero /\
 weights=witness_weights /\ output=witness_output /\ params=witness_params /\
 input_domain F input zero weights params 5 5 1 0 3 4 /\
 output_layout output 12 36 5 5 4 3 /\ output_owned W output 12 36 4 0 3 3 /\
 present F(E(min_expr params)) /\ present F(E(max_expr params)) /\
 bits32(get F(E(min_expr params)))=bits32(of32 lo25) /\
 bits32(get F(E(max_expr params)))=bits32(of32 hi25).
Definition original_full_require E vmax vf F O W input zero weights output params : Assertion :=
 “ original_pure_require E vmax vf F W input zero weights output params ” &&
 ro_data F ** out_data W O.
Lemma witness_one_absent : ~present witness_memory 1.
Proof. vm_compute;intuition congruence. Qed.
Theorem collapsed_address_no_pure_witness : forall vmax vf F W input zero weights output params,
 ~ original_pure_require E0 vmax vf F W input zero weights output params.
Proof.
 intros vmax vf F W input zero weights output params H.
 destruct H as [_ [HF [_ [_ [_ [_ [_ [_ [_ [_ [HP _]]]]]]]]]]].
 subst F;exact(witness_one_absent HP).
Qed.
Theorem collapsed_address_no_full_witness : forall vmax vf F O W input zero weights output params h,
 ~ original_full_require E0 vmax vf F O W input zero weights output params h.
Proof.
 intros vmax vf F O W input zero weights output params h H.
 destruct H as [HP _].
 exact(collapsed_address_no_pure_witness vmax vf F W input zero weights output params HP).
Qed.
Theorem approved_address_model_without_full_witness :
 Axs E0 (fun _ _=>True)(fun _ _=>True)
 (sz_of 8 (fun _=>0)(fun _=>0)(fun _=>0)SA0) /\
 forall vmax vf F O W input zero weights output params h,
 ~original_full_require E0 vmax vf F O W input zero weights output params h.
Proof.
 split.
 - unfold Axs,E0;repeat split;try(intros;exact I);try(intros;discriminate).
 - exact collapsed_address_no_full_witness.
Qed.
Print Assumptions actual_min_expr.
Print Assumptions actual_max_expr.
Print Assumptions witness_one_absent.
Print Assumptions collapsed_address_no_pure_witness.
Print Assumptions collapsed_address_no_full_witness.
Print Assumptions approved_address_model_without_full_witness.
