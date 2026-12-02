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
Require Import C04Spec.Model.
Require Import C04Spec.Memory C04Spec.StructsNeon.
Require Import C04Spec.DomainFacts.
Require Import NeonLib.NeonLib C04Join.OutputMemory C04Join.OutputBridge C04Join.OutputWindowsAll.
Require Import C04Lane.OutputLane.
Require Import C04Rvv.CellRead.
Require Import C04Rvv.RowPrefixFacts C04Rvv.OutputSpan VektoRvv.RvvModel.
Require Import C04Rvv.OutputRead.
Require Import C04Bridge.Cex C04Rvv.CounterexampleCells C04Rvv.SpecFacts C04Rvv.ComparatorFacts.
Local Open Scope sac.
From specmemory Require Import specmemory_strategy_goal.
From specmemory Require Import specmemory_strategy_proof.

(*----- Function compare_witness_pixel -----*)

Definition compare_witness_pixel_safety_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (a: fp32) (PreH1 : (fp32_eq a (of32 (1065353216)) )) (PreH2 : (fp_related a (of32 (0)) )) (PreH3 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  ((( &( "x" ) )) # Ptr  |-> x_pre)
  **  ((( &( "y" ) )) # Ptr  |-> y_pre)
  **  ((x_pre) # Float  |-> a)
  **  ((y_pre) # Float  |-> (of32 (1065353216)))
|--
  “ False ”
.

Definition compare_witness_pixel_return_wit_1 := 
forall (y_pre: Z) (x_pre: Z) (a: fp32) (PreH1 : (fp32_ne a (of32 (1065353216)) )) (PreH2 : (fp_related a (of32 (0)) )) (PreH3 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  ((x_pre) # Float  |-> a)
  **  ((y_pre) # Float  |-> (of32 (1065353216)))
|--
  “ (1 = 1) ”
  &&  ((x_pre) # Float  |-> a)
  **  ((y_pre) # Float  |-> (of32 (1065353216)))
.

(*----- Function originals_differ -----*)

Definition originals_differ_safety_wit_1 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_2 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_3 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition originals_differ_safety_wit_4 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition originals_differ_safety_wit_5 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition originals_differ_safety_wit_6 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_safety_wit_7 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition originals_differ_safety_wit_8 := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (36 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 36) ”
.

Definition originals_differ_safety_wit_9 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  ((( &( "first" ) )) # Float  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
  **  (out_data W OA )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_safety_wit_10 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_11 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_12 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition originals_differ_safety_wit_13 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition originals_differ_safety_wit_14 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition originals_differ_safety_wit_15 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_safety_wit_16 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition originals_differ_safety_wit_17 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (36 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 36) ”
.

Definition originals_differ_safety_wit_18 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (OB: OutState) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (sequential_witness O OA OB )) (PreH11 : (fp_related first (of32 (0)) )) (PreH12 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH13 : (output_readable W OB witness_output 4 (of32 (1065353216)) )) ,
  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  ((( &( "first" ) )) # Float  |-> first)
  **  (ro_data F )
  **  (out_data W OB )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_entail_wit_1 := 
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (F = witness_memory)) (PreH5 : (input_pre = witness_input)) (PreH6 : (zero_pre = witness_zero)) (PreH7 : (weights_pre = witness_weights)) (PreH8 : (output_pre = witness_output)) (PreH9 : (params_pre = witness_params)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  (ro_data F )
  **  (out_data W OA_2 )
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
|--
  EX (a: fp32)  (OA: OutState) ,
  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
  **  (out_data W OA )
) \/
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (F = witness_memory)) (PreH5 : (input_pre = witness_input)) (PreH6 : (zero_pre = witness_zero)) (PreH7 : (weights_pre = witness_weights)) (PreH8 : (output_pre = witness_output)) (PreH9 : (params_pre = witness_params)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  TT && emp 
|--
  EX (a: fp32) ,
  “ (input_domain witness_memory witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present witness_memory &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present witness_memory &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (witness_memory) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (witness_memory) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA_2 (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA_2 witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  emp
).

Definition originals_differ_entail_wit_2 := 
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA_2 (witness_A_from (O)) )) (PreH11 : (output_readable W OA_2 witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (ro_data F )
  **  (out_data W (named_B (F) (OA_2) (witness_input) (witness_zero) (witness_weights) (witness_output) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )
|--
  EX (OA: OutState)  (OB: OutState) ,
  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (sequential_witness O OA OB ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ” 
  &&  “ (output_readable W OB witness_output 4 (of32 (1065353216)) ) ”
  &&  (ro_data F )
  **  (out_data W OB )
) \/
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA_2 (witness_A_from (O)) )) (PreH11 : (output_readable W OA_2 witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  TT && emp 
|--
  EX (OA: OutState) ,
  “ (sequential_witness O OA (named_B (witness_memory) (OA_2) (witness_input) (witness_zero) (witness_weights) (witness_output) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) ) ” 
  &&  “ (output_readable W (named_B (witness_memory) (OA_2) (witness_input) (witness_zero) (witness_weights) (witness_output) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) witness_output 4 (of32 (1065353216)) ) ”
  &&  emp
).

Definition originals_differ_return_wit_1 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA_2: OutState) (OB_2: OutState) (first: fp32) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (vsl_ok 16 vf )) (PreH3 : (F = witness_memory)) (PreH4 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH5 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH6 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH8 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH10 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH11 : (sequential_witness O OA_2 OB_2 )) (PreH12 : (fp_related first (of32 (0)) )) (PreH13 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH14 : (output_readable W OB_2 witness_output 4 (of32 (1065353216)) )) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> (of32 (1065353216)))
  **  (output_read_loan W OB_2 (witness_output + (4 * sizeof(FLOAT))) (of32 (1065353216)) )
  **  (ro_data F )
|--
  EX (OA: OutState)  (OB: OutState) ,
  “ (retval = 1) ” 
  &&  “ (sequential_witness O OA OB ) ”
  &&  (ro_data F )
  **  (out_data W OB )
.

Definition originals_differ_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "zero" ) )) # Ptr  |-> zero_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "output" ) )) # Ptr  |-> output_pre)
  **  ((( &( "params" ) )) # Ptr  |-> params_pre)
  **  (ro_data F )
  **  (out_data W O )
|--
  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input_pre = input_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (weights_pre = weights_pre) ” 
  &&  “ (output_pre = output_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ”
.

Definition originals_differ_partial_solve_wit_1_aux := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_pre = witness_input)) (PreH4 : (zero_pre = witness_zero)) (PreH5 : (weights_pre = witness_weights)) (PreH6 : (output_pre = witness_output)) (PreH7 : (params_pre = witness_params)) (PreH8 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH9 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH10 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH11 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH12 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH13 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH14 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  (ro_data F )
  **  (out_data W O )
|--
  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input_pre = input_pre) ” 
  &&  “ (zero_pre = zero_pre) ” 
  &&  “ (weights_pre = weights_pre) ” 
  &&  “ (output_pre = output_pre) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params_pre = params_pre) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_pre = witness_input) ” 
  &&  “ (zero_pre = witness_zero) ” 
  &&  “ (weights_pre = witness_weights) ” 
  &&  “ (output_pre = witness_output) ” 
  &&  “ (params_pre = witness_params) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ”
  &&  (ro_data F )
  **  (out_data W O )
.

Definition originals_differ_partial_solve_wit_1 := originals_differ_partial_solve_wit_1_pure -> originals_differ_partial_solve_wit_1_aux.

Definition originals_differ_partial_solve_wit_2 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (ro_data F )
  **  (out_data W OA )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  (ro_data F )
.

Definition originals_differ_partial_solve_wit_3_pure := 
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (witness_input = witness_input) ” 
  &&  “ (witness_zero = witness_zero) ” 
  &&  “ (witness_weights = witness_weights) ” 
  &&  “ (witness_output = witness_output) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (witness_params = witness_params) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (b_prefix_domain F witness_input witness_zero 5 5 ) ” 
  &&  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ”
) \/
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ” 
  &&  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ”
).

Definition originals_differ_partial_solve_wit_3_pure_split_goal_1 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ”
.

Definition originals_differ_partial_solve_wit_3_pure_split_goal_2 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  (ro_data F )
|--
  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ”
.

Definition originals_differ_partial_solve_wit_3_aux := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (a: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (state_related OA (witness_A_from (O)) )) (PreH11 : (output_readable W OA witness_output 4 a )) (PreH12 : (fp_related a (of32 (0)) )) (PreH13 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (witness_output + (4 * sizeof(FLOAT))) a )
  **  (ro_data F )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (witness_input = witness_input) ” 
  &&  “ (witness_zero = witness_zero) ” 
  &&  “ (witness_weights = witness_weights) ” 
  &&  “ (witness_output = witness_output) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (witness_params = witness_params) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (b_prefix_domain F witness_input witness_zero 5 5 ) ” 
  &&  “ (b_prefix_domain witness_memory witness_input witness_zero 5 5 ) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (witness_A_from (O)) ) ” 
  &&  “ (output_readable W OA witness_output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  (ro_data F )
  **  (out_data W OA )
.

Definition originals_differ_partial_solve_wit_3 := originals_differ_partial_solve_wit_3_pure -> originals_differ_partial_solve_wit_3_aux.

Definition originals_differ_partial_solve_wit_4_pure := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (OB: OutState) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (sequential_witness O OA OB )) (PreH11 : (fp_related first (of32 (0)) )) (PreH12 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH13 : (output_readable W OB witness_output 4 (of32 (1065353216)) )) ,
  ((( &( "input" ) )) # Ptr  |-> witness_input)
  **  ((( &( "zero" ) )) # Ptr  |-> witness_zero)
  **  ((( &( "weights" ) )) # Ptr  |-> witness_weights)
  **  ((( &( "output" ) )) # Ptr  |-> witness_output)
  **  ((( &( "params" ) )) # Ptr  |-> witness_params)
  **  ((( &( "first" ) )) # Float  |-> first)
  **  (ro_data F )
  **  (out_data W OB )
|--
  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ”
.

Definition originals_differ_partial_solve_wit_4_aux := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (OA: OutState) (OB: OutState) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (F = witness_memory)) (PreH3 : (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 )) (PreH4 : (output_layout witness_output 12 36 5 5 4 3 )) (PreH5 : (output_owned W witness_output 12 36 4 0 3 3 )) (PreH6 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH7 : (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH8 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH9 : ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH10 : (sequential_witness O OA OB )) (PreH11 : (fp_related first (of32 (0)) )) (PreH12 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH13 : (output_readable W OB witness_output 4 (of32 (1065353216)) )) ,
  (ro_data F )
  **  (out_data W OB )
|--
  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (F = witness_memory) ” 
  &&  “ (input_domain F witness_input witness_zero witness_weights witness_params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout witness_output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W witness_output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((witness_params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (sequential_witness O OA OB ) ” 
  &&  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ” 
  &&  “ (output_readable W OB witness_output 4 (of32 (1065353216)) ) ”
  &&  (((witness_output + (4 * sizeof(FLOAT)))) # Float  |-> (of32 (1065353216)))
  **  (output_read_loan W OB (witness_output + (4 * sizeof(FLOAT))) (of32 (1065353216)) )
  **  (ro_data F )
.

Definition originals_differ_partial_solve_wit_4 := originals_differ_partial_solve_wit_4_pure -> originals_differ_partial_solve_wit_4_aux.

Module Type VC_Correct.

Include specmemory_Strategy_Correct.

Axiom proof_of_compare_witness_pixel_safety_wit_1 : compare_witness_pixel_safety_wit_1.
Axiom proof_of_compare_witness_pixel_return_wit_1 : compare_witness_pixel_return_wit_1.
Axiom proof_of_originals_differ_safety_wit_1 : originals_differ_safety_wit_1.
Axiom proof_of_originals_differ_safety_wit_2 : originals_differ_safety_wit_2.
Axiom proof_of_originals_differ_safety_wit_3 : originals_differ_safety_wit_3.
Axiom proof_of_originals_differ_safety_wit_4 : originals_differ_safety_wit_4.
Axiom proof_of_originals_differ_safety_wit_5 : originals_differ_safety_wit_5.
Axiom proof_of_originals_differ_safety_wit_6 : originals_differ_safety_wit_6.
Axiom proof_of_originals_differ_safety_wit_7 : originals_differ_safety_wit_7.
Axiom proof_of_originals_differ_safety_wit_8 : originals_differ_safety_wit_8.
Axiom proof_of_originals_differ_safety_wit_9 : originals_differ_safety_wit_9.
Axiom proof_of_originals_differ_safety_wit_10 : originals_differ_safety_wit_10.
Axiom proof_of_originals_differ_safety_wit_11 : originals_differ_safety_wit_11.
Axiom proof_of_originals_differ_safety_wit_12 : originals_differ_safety_wit_12.
Axiom proof_of_originals_differ_safety_wit_13 : originals_differ_safety_wit_13.
Axiom proof_of_originals_differ_safety_wit_14 : originals_differ_safety_wit_14.
Axiom proof_of_originals_differ_safety_wit_15 : originals_differ_safety_wit_15.
Axiom proof_of_originals_differ_safety_wit_16 : originals_differ_safety_wit_16.
Axiom proof_of_originals_differ_safety_wit_17 : originals_differ_safety_wit_17.
Axiom proof_of_originals_differ_safety_wit_18 : originals_differ_safety_wit_18.
Axiom proof_of_originals_differ_entail_wit_1 : originals_differ_entail_wit_1.
Axiom proof_of_originals_differ_entail_wit_2 : originals_differ_entail_wit_2.
Axiom proof_of_originals_differ_return_wit_1 : originals_differ_return_wit_1.
Axiom proof_of_originals_differ_partial_solve_wit_1_pure : originals_differ_partial_solve_wit_1_pure.
Axiom proof_of_originals_differ_partial_solve_wit_1 : originals_differ_partial_solve_wit_1.
Axiom proof_of_originals_differ_partial_solve_wit_2 : originals_differ_partial_solve_wit_2.
Axiom proof_of_originals_differ_partial_solve_wit_3_pure : originals_differ_partial_solve_wit_3_pure.
Axiom proof_of_originals_differ_partial_solve_wit_3 : originals_differ_partial_solve_wit_3.
Axiom proof_of_originals_differ_partial_solve_wit_4_pure : originals_differ_partial_solve_wit_4_pure.
Axiom proof_of_originals_differ_partial_solve_wit_4 : originals_differ_partial_solve_wit_4.

End VC_Correct.
