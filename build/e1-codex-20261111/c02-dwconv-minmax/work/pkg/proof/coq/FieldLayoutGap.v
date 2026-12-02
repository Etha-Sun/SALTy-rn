(* Parameter-address notation and a necessity lemma. Field offsets remain explicit representation arguments in the complete typed caller witness (W29 pattern); no layout axiom is introduced. *)
From Coq Require Import ZArith Strings.String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Dwconv Require Import SourceWitness.
Import Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.
Definition dw_param_min_addr(p:Z):Z :=
 &((p) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min").
Definition dw_param_max_addr(p:Z):Z :=
 &((p) # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max").
Lemma cex_bounds_distinct : cex_lo<>cex_hi.
Proof. vm_compute;discriminate. Qed.
Lemma cex_params_require_distinct_fields : forall F p,
 dw_same cex_lo(dw_get F(dw_param_min_addr p)) ->
 dw_same cex_hi(dw_get F(dw_param_max_addr p)) ->
 dw_param_min_addr p<>dw_param_max_addr p.
Proof.
 intros F p Hl Hh He. unfold dw_same in *. rewrite He in Hl.
 apply cex_bounds_distinct. congruence.
Qed.
Print Assumptions cex_params_require_distinct_fields.
