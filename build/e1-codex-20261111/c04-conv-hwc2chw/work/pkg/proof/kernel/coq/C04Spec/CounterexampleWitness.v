(* [VEKTO-M-field-distinct]: a premise of originals_differ witnesses only.
   Both fields are valid float addresses and own disjoint four-byte regions.
   No concrete field offset is assumed (MSG-38).
   The symbolic map theorem does not assert that a heap exists. *)
From Coq Require Import ZArith String List Lia.
From SimpleC.SL Require Import CNotation Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Bridge Require Import Cex.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope Z_scope.
Definition cex_min_addr p :=
 eval_addr_expr (RE_addr_of (LE_dot_field
  (LE_arrow_field (RE_const p (FET_alias "xnn_f32_minmax_params")) "scalar") "min")).
Definition cex_max_addr p :=
 eval_addr_expr (RE_addr_of (LE_dot_field
  (LE_arrow_field (RE_const p (FET_alias "xnn_f32_minmax_params")) "scalar") "max")).
Definition cex_field_separated p :=
 cex_min_addr p + 4 <= cex_max_addr p \/ cex_max_addr p + 4 <= cex_min_addr p.
Definition cex_field_distinct p :=
 isvalidptr_float (cex_min_addr p) /\
 isvalidptr_float (cex_max_addr p) /\ cex_field_separated p.
Definition cex_symbolic_fields p : ROMap :=
 [(cex_min_addr p, of32 lo25); (cex_max_addr p, of32 hi25)].
Theorem cex_symbolic_field_values : forall p, cex_field_distinct p ->
 present (cex_symbolic_fields p) (cex_min_addr p) /\
 present (cex_symbolic_fields p) (cex_max_addr p) /\
 bits32 (get (cex_symbolic_fields p) (cex_min_addr p)) = bits32 (of32 lo25) /\
 bits32 (get (cex_symbolic_fields p) (cex_max_addr p)) = bits32 (of32 hi25).
Proof.
 intros p [_ [_ Hd]].
 assert (Hne : (cex_max_addr p =? cex_min_addr p) = false).
 { apply Z.eqb_neq; unfold cex_field_separated in Hd; lia. }
 unfold present, cex_symbolic_fields; cbn [get].
 rewrite !Z.eqb_refl, Hne. repeat split; simpl; auto.
Qed.
Print Assumptions cex_symbolic_field_values.
