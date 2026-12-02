From Coq Require Import ZArith List String.
From SimpleC.SL Require Import CNotation Mem SeparationLogic FloatLib.
From C04Spec Require Import Model CounterexampleWitness.
From C04Bridge Require Import Cex.
From VektoRvv Require Import RvvModel.
From C04Witness Require Import SymbolicData Entry.
Import Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope string_scope. Local Open Scope sac.
Definition actual_entry (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) : Assertion :=
“(vsl_ok 16 vf )” &&
“(slot_ok T )” &&
“(cex_field_distinct params_pre )” &&
“(F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))” &&
“(input_pre = (T + 4096 ))” &&
“(zero_pre = (T + 12288 ))” &&
“(weights_pre = (T + 8192 ))” &&
“(output_pre = (T + 20480 ))” &&
“(params_pre = 4)” &&
“(input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )” &&
“(output_layout output_pre 12 36 5 5 4 3 )” &&
“(output_owned W output_pre 12 36 4 0 3 3 )” &&
“(present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )” &&
“(present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )” &&
“((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))” &&
“((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))” &&
ro_data F ** out_data W O.
Theorem exact_generated_require : forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) h,
 actual_entry params_pre output_pre weights_pre zero_pre input_pre vf W O F T h <->
 symbolic_require 16 vf T F O W input_pre zero_pre weights_pre output_pre params_pre h.
Proof.
 intros;unfold actual_entry,symbolic_require,andp,coq_prop,slot_ok,cex_min_addr,cex_max_addr;tauto.
Qed.
Theorem actual_entry_nonempty : forall vf,vsl_ok 16 vf->cex_field_distinct 4->
 exists t F W h,actual_entry 4(t+20480)(t+8192)(t+12288)(t+4096)vf W initial F t h.
Proof.
 intros vf Hv Hfields;destruct(symbolic_entry_nonempty 16 vf Hv Hfields)as[t[F[W[h Hh]]]].
 exists t,F,W,h;apply exact_generated_require;exact Hh.
Qed.
Print Assumptions exact_generated_require.
Print Assumptions actual_entry_nonempty.
