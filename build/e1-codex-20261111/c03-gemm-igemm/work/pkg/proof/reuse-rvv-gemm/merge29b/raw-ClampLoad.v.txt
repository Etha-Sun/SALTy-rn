Require Import Coq.ZArith.ZArith.
Require Import Coq.Bool.Bool.
Require Import Coq.Strings.String.
Require Import Coq.Strings.Ascii.
Require Import Coq.Lists.List.
Require Import Coq.Classes.RelationClasses.
Require Import Coq.Classes.Morphisms.
Require Import Coq.micromega.Psatz.
Require Import Coq.Sorting.Permutation.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
Require Import SetsClass.SetsClass. Import SetsNotation.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.ProbeGeometry C03Gemm.OutputFinish C03Gemm.Progress RvvVector RvvOriginalVector C03Conditions.Conditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function gemm_clamp_load_probe -----*)

Definition gemm_clamp_load_probe_entail_wit_1 := 
forall (params_pre: Z) (hi: fp32) (lo: fp32) (BP: Z) (PreH1 : (params_pre = BP)) ,
  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  “ ((bits32 (lo)) = (bits32 (lo))) ” 
  &&  “ ((bits32 (hi)) = (bits32 (hi))) ”
  &&  ((( &( "params" ) )) # Ptr  |-> BP)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition gemm_clamp_load_probe_return_wit_1 := 
forall (hi: fp32) (lo: fp32) (BP: Z) (min_v: fp32) (max_v: fp32) (PreH1 : ((bits32 (min_v)) = (bits32 (lo)))) (PreH2 : ((bits32 (max_v)) = (bits32 (hi)))) ,
  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition gemm_clamp_load_probe_partial_solve_wit_1 := 
forall (params_pre: Z) (hi: fp32) (lo: fp32) (BP: Z) (PreH1 : (params_pre = BP)) ,
  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre = BP) ”
  &&  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
.

Definition gemm_clamp_load_probe_partial_solve_wit_2 := 
forall (params_pre: Z) (hi: fp32) (lo: fp32) (BP: Z) (PreH1 : (params_pre = BP)) ,
  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
  **  ((&((BP)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
|--
  “ (params_pre = BP) ”
  &&  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max")) # Float  |-> hi)
  **  ((&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min")) # Float  |-> lo)
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_gemm_clamp_load_probe_entail_wit_1 : gemm_clamp_load_probe_entail_wit_1.
Axiom proof_of_gemm_clamp_load_probe_return_wit_1 : gemm_clamp_load_probe_return_wit_1.
Axiom proof_of_gemm_clamp_load_probe_partial_solve_wit_1 : gemm_clamp_load_probe_partial_solve_wit_1.
Axiom proof_of_gemm_clamp_load_probe_partial_solve_wit_2 : gemm_clamp_load_probe_partial_solve_wit_2.

End VC_Correct.
