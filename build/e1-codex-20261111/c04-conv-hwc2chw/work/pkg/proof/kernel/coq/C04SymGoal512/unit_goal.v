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
Require Import C04Spec.CounterexampleWitness C04Witness.SymbolicData C04Witness.Numerical C04Witness.CallFacts.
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  ((( &( "first" ) )) # Float  |->_)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
  **  (out_data W OA )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_safety_wit_10 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_11 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition originals_differ_safety_wit_12 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition originals_differ_safety_wit_13 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition originals_differ_safety_wit_14 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition originals_differ_safety_wit_15 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_safety_wit_16 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (12 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 12) ”
.

Definition originals_differ_safety_wit_17 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (36 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 36) ”
.

Definition originals_differ_safety_wit_18 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (OB: OutState) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA OB )) (PreH18 : (fp_related first (of32 (0)) )) (PreH19 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH20 : (output_readable W OB output 4 (of32 (1065353216)) )) ,
  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "first" ) )) # Float  |-> first)
  **  (ro_data F )
  **  (out_data W OB )
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition originals_differ_entail_wit_1 := 
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (slot_ok T )) (PreH5 : (cex_field_distinct params_pre )) (PreH6 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH7 : (input_pre = (T + 4096 ))) (PreH8 : (zero_pre = (T + 12288 ))) (PreH9 : (weights_pre = (T + 8192 ))) (PreH10 : (output_pre = (T + 20480 ))) (PreH11 : (params_pre = 4)) (PreH12 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH13 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH14 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH15 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH16 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH17 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH18 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  (ro_data F )
  **  (out_data W OA_2 )
|--
  EX (a: fp32)  (OA: OutState) ,
  “ (vsl_ok 16 vf ) ” 
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params_pre ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre))))) ” 
  &&  “ (input_pre = (T + 4096 )) ” 
  &&  “ (zero_pre = (T + 12288 )) ” 
  &&  “ (weights_pre = (T + 8192 )) ” 
  &&  “ (output_pre = (T + 20480 )) ” 
  &&  “ (params_pre = 4) ” 
  &&  “ (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output_pre 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output_pre 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (sym_A (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre))) (O)) ) ” 
  &&  “ (output_readable W OA output_pre 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  (ro_data F )
  **  (out_data W OA )
) \/
(
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (PreH1 : (state_related OA_2 (named_A (F) (O) (input_pre) (zero_pre) (weights_pre) (output_pre) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )) (PreH2 : (unwritten_frame O OA_2 output_pre 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) )) (PreH3 : (vsl_ok 16 vf )) (PreH4 : (slot_ok T )) (PreH5 : (cex_field_distinct params_pre )) (PreH6 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH7 : (input_pre = (T + 4096 ))) (PreH8 : (zero_pre = (T + 12288 ))) (PreH9 : (weights_pre = (T + 8192 ))) (PreH10 : (output_pre = (T + 20480 ))) (PreH11 : (params_pre = 4)) (PreH12 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH13 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH14 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH15 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH16 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH17 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH18 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
  TT && emp 
|--
  EX (a: fp32) ,
  “ (state_related OA_2 (sym_A (T) ((cex_min_addr (4))) ((cex_max_addr (4))) (O)) ) ” 
  &&  “ (output_readable W OA_2 (T + 20480 ) 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  emp
).

Definition originals_differ_entail_wit_2 := 
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA_2 (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA_2 output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (ro_data F )
  **  (out_data W (named_B (F) (OA_2) (input) (zero) (weights) (output) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) )
|--
  EX (OA: OutState)  (OB: OutState) ,
  “ (vsl_ok 16 vf ) ” 
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params))))) ” 
  &&  “ (input = (T + 4096 )) ” 
  &&  “ (zero = (T + 12288 )) ” 
  &&  “ (weights = (T + 8192 )) ” 
  &&  “ (output = (T + 20480 )) ” 
  &&  “ (params = 4) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA OB ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ” 
  &&  “ (output_readable W OB output 4 (of32 (1065353216)) ) ”
  &&  (ro_data F )
  **  (out_data W OB )
) \/
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA_2 (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA_2 output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  TT && emp 
|--
  EX (OA: OutState) ,
  “ (sym_sequential T (cex_min_addr (4)) (cex_max_addr (4)) O OA (named_B ((read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4))))) (OA_2) ((T + 4096 )) ((T + 12288 )) ((T + 8192 )) ((T + 20480 )) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) ) ” 
  &&  “ (output_readable W (named_B ((read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4))))) (OA_2) ((T + 4096 )) ((T + 12288 )) ((T + 8192 )) ((T + 20480 )) (5) (5) (1) (4) (12) (36) (0) (3) ((bits32 ((of32 (lo25))))) ((bits32 ((of32 (hi25)))))) (T + 20480 ) 4 (of32 (1065353216)) ) ”
  &&  emp
).

Definition originals_differ_return_wit_1 := 
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (OB_2: OutState) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (first: fp32) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (vsl_ok 16 vf )) (PreH3 : (slot_ok T )) (PreH4 : (cex_field_distinct params )) (PreH5 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH6 : (input = (T + 4096 ))) (PreH7 : (zero = (T + 12288 ))) (PreH8 : (weights = (T + 8192 ))) (PreH9 : (output = (T + 20480 ))) (PreH10 : (params = 4)) (PreH11 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH12 : (output_layout output 12 36 5 5 4 3 )) (PreH13 : (output_owned W output 12 36 4 0 3 3 )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH15 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH17 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH18 : (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA_2 OB_2 )) (PreH19 : (fp_related first (of32 (0)) )) (PreH20 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH21 : (output_readable W OB_2 output 4 (of32 (1065353216)) )) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> (of32 (1065353216)))
  **  (output_read_loan W OB_2 (output + (4 * sizeof(FLOAT))) (of32 (1065353216)) )
  **  (ro_data F )
|--
  EX (OA: OutState)  (OB: OutState) ,
  “ (retval = 1) ” 
  &&  “ (sym_sequential T (cex_min_addr (4)) (cex_max_addr (4)) O OA OB ) ”
  &&  (ro_data F )
  **  (out_data W OB )
) \/
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA_2: OutState) (OB_2: OutState) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (first: fp32) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (vsl_ok 16 vf )) (PreH3 : (slot_ok T )) (PreH4 : (cex_field_distinct params )) (PreH5 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH6 : (input = (T + 4096 ))) (PreH7 : (zero = (T + 12288 ))) (PreH8 : (weights = (T + 8192 ))) (PreH9 : (output = (T + 20480 ))) (PreH10 : (params = 4)) (PreH11 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH12 : (output_layout output 12 36 5 5 4 3 )) (PreH13 : (output_owned W output 12 36 4 0 3 3 )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH15 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH17 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH18 : (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA_2 OB_2 )) (PreH19 : (fp_related first (of32 (0)) )) (PreH20 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH21 : (output_readable W OB_2 output 4 (of32 (1065353216)) )) ,
  TT && emp 
|--
  EX (OA: OutState) ,
  “ (sym_sequential T (cex_min_addr (4)) (cex_max_addr (4)) O OA OB_2 ) ”
  &&  emp
).

Definition originals_differ_partial_solve_wit_1_pure := 
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
forall (params_pre: Z) (output_pre: Z) (weights_pre: Z) (zero_pre: Z) (input_pre: Z) (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params_pre )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre)))))) (PreH5 : (input_pre = (T + 4096 ))) (PreH6 : (zero_pre = (T + 12288 ))) (PreH7 : (weights_pre = (T + 8192 ))) (PreH8 : (output_pre = (T + 20480 ))) (PreH9 : (params_pre = 4)) (PreH10 : (input_domain F input_pre zero_pre weights_pre params_pre 5 5 1 0 3 4 )) (PreH11 : (output_layout output_pre 12 36 5 5 4 3 )) (PreH12 : (output_owned W output_pre 12 36 4 0 3 3 )) (PreH13 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params_pre)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) ,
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
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params_pre ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params_pre))) ((cex_max_addr (params_pre))))) ” 
  &&  “ (input_pre = (T + 4096 )) ” 
  &&  “ (zero_pre = (T + 12288 )) ” 
  &&  “ (weights_pre = (T + 8192 )) ” 
  &&  “ (output_pre = (T + 20480 )) ” 
  &&  “ (params_pre = 4) ” 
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
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (ro_data F )
  **  (out_data W OA )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params))))) ” 
  &&  “ (input = (T + 4096 )) ” 
  &&  “ (zero = (T + 12288 )) ” 
  &&  “ (weights = (T + 8192 )) ” 
  &&  “ (output = (T + 20480 )) ” 
  &&  “ (params = 4) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) ) ” 
  &&  “ (output_readable W OA output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  (ro_data F )
.

Definition originals_differ_partial_solve_wit_3_pure := 
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input = input) ” 
  &&  “ (zero = zero) ” 
  &&  “ (weights = weights) ” 
  &&  “ (output = output) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params = params) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (b_prefix_domain F input zero 5 5 ) ” 
  &&  “ (b_prefix_domain (read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4)))) (T + 4096 ) (T + 12288 ) 5 5 ) ”
) \/
(
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (b_prefix_domain (read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4)))) (T + 4096 ) (T + 12288 ) 5 5 ) ” 
  &&  “ (b_prefix_domain F (T + 4096 ) (T + 12288 ) 5 5 ) ”
).

Definition originals_differ_partial_solve_wit_3_pure_split_goal_1 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (b_prefix_domain (read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4)))) (T + 4096 ) (T + 12288 ) 5 5 ) ”
.

Definition originals_differ_partial_solve_wit_3_pure_split_goal_2 := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (out_data W OA )
  **  ((( &( "first" ) )) # Float  |-> a)
  **  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  (ro_data F )
|--
  “ (b_prefix_domain F (T + 4096 ) (T + 12288 ) 5 5 ) ”
.

Definition originals_differ_partial_solve_wit_3_aux := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (a: fp32) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) )) (PreH18 : (output_readable W OA output 4 a )) (PreH19 : (fp_related a (of32 (0)) )) (PreH20 : ~((fp32_eq a (of32 (1065353216)) ))) ,
  (((output + (4 * sizeof(FLOAT)))) # Float  |-> a)
  **  (output_read_loan W OA (output + (4 * sizeof(FLOAT))) a )
  **  (ro_data F )
|--
  “ (vsl_ok 16 vf ) ” 
  &&  “ (5 = 5) ” 
  &&  “ (5 = 5) ” 
  &&  “ (0 = 0) ” 
  &&  “ (3 = 3) ” 
  &&  “ (input = input) ” 
  &&  “ (zero = zero) ” 
  &&  “ (weights = weights) ” 
  &&  “ (output = output) ” 
  &&  “ (1 = 1) ” 
  &&  “ (4 = 4) ” 
  &&  “ (12 = 12) ” 
  &&  “ (36 = 36) ” 
  &&  “ (params = params) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 ((5 + 1 ) ÷ 2 ) ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 5) ” 
  &&  “ (0 < 4) ” 
  &&  “ (0 <= 1) ” 
  &&  “ (1 <= 1) ” 
  &&  “ (0 <= 0) ” 
  &&  “ (0 < 3) ” 
  &&  “ (b_prefix_domain F input zero 5 5 ) ” 
  &&  “ (b_prefix_domain (read_map (T) ((cex_min_addr (4))) ((cex_max_addr (4)))) (T + 4096 ) (T + 12288 ) 5 5 ) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params))))) ” 
  &&  “ (input = (T + 4096 )) ” 
  &&  “ (zero = (T + 12288 )) ” 
  &&  “ (weights = (T + 8192 )) ” 
  &&  “ (output = (T + 20480 )) ” 
  &&  “ (params = 4) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (state_related OA (sym_A (T) ((cex_min_addr (params))) ((cex_max_addr (params))) (O)) ) ” 
  &&  “ (output_readable W OA output 4 a ) ” 
  &&  “ (fp_related a (of32 (0)) ) ” 
  &&  “ ~((fp32_eq a (of32 (1065353216)) )) ”
  &&  (ro_data F )
  **  (out_data W OA )
.

Definition originals_differ_partial_solve_wit_3 := originals_differ_partial_solve_wit_3_pure -> originals_differ_partial_solve_wit_3_aux.

Definition originals_differ_partial_solve_wit_4_pure := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (OB: OutState) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA OB )) (PreH18 : (fp_related first (of32 (0)) )) (PreH19 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH20 : (output_readable W OB output 4 (of32 (1065353216)) )) ,
  ((( &( "params" ) )) # Ptr  |-> params)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "zero" ) )) # Ptr  |-> zero)
  **  ((( &( "weights" ) )) # Ptr  |-> weights)
  **  ((( &( "output" ) )) # Ptr  |-> output)
  **  ((( &( "first" ) )) # Float  |-> first)
  **  (ro_data F )
  **  (out_data W OB )
|--
  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ”
.

Definition originals_differ_partial_solve_wit_4_aux := 
forall (vf: (Z -> Z)) (W: (@list Z)) (O: OutState) (F: ROMap) (T: Z) (OA: OutState) (OB: OutState) (params: Z) (input: Z) (zero: Z) (weights: Z) (output: Z) (first: fp32) (PreH1 : (vsl_ok 16 vf )) (PreH2 : (slot_ok T )) (PreH3 : (cex_field_distinct params )) (PreH4 : (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params)))))) (PreH5 : (input = (T + 4096 ))) (PreH6 : (zero = (T + 12288 ))) (PreH7 : (weights = (T + 8192 ))) (PreH8 : (output = (T + 20480 ))) (PreH9 : (params = 4)) (PreH10 : (input_domain F input zero weights params 5 5 1 0 3 4 )) (PreH11 : (output_layout output 12 36 5 5 4 3 )) (PreH12 : (output_owned W output 12 36 4 0 3 3 )) (PreH13 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") )) (PreH14 : (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") )) (PreH15 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25)))))) (PreH16 : ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25)))))) (PreH17 : (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA OB )) (PreH18 : (fp_related first (of32 (0)) )) (PreH19 : ~((fp32_eq first (of32 (1065353216)) ))) (PreH20 : (output_readable W OB output 4 (of32 (1065353216)) )) ,
  (ro_data F )
  **  (out_data W OB )
|--
  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ” 
  &&  “ (vsl_ok 16 vf ) ” 
  &&  “ (slot_ok T ) ” 
  &&  “ (cex_field_distinct params ) ” 
  &&  “ (F = (read_map (T) ((cex_min_addr (params))) ((cex_max_addr (params))))) ” 
  &&  “ (input = (T + 4096 )) ” 
  &&  “ (zero = (T + 12288 )) ” 
  &&  “ (weights = (T + 8192 )) ” 
  &&  “ (output = (T + 20480 )) ” 
  &&  “ (params = 4) ” 
  &&  “ (input_domain F input zero weights params 5 5 1 0 3 4 ) ” 
  &&  “ (output_layout output 12 36 5 5 4 3 ) ” 
  &&  “ (output_owned W output 12 36 4 0 3 3 ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min") ) ” 
  &&  “ (present F &((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max") ) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "min"))))) = (bits32 ((of32 (lo25))))) ” 
  &&  “ ((bits32 ((get (F) (&((params)  # "xnn_f32_minmax_params" ->ₛ "scalar" .ₛ "max"))))) = (bits32 ((of32 (hi25))))) ” 
  &&  “ (sym_sequential T (cex_min_addr (params)) (cex_max_addr (params)) O OA OB ) ” 
  &&  “ (fp_related first (of32 (0)) ) ” 
  &&  “ ~((fp32_eq first (of32 (1065353216)) )) ” 
  &&  “ (output_readable W OB output 4 (of32 (1065353216)) ) ”
  &&  (((output + (4 * sizeof(FLOAT)))) # Float  |-> (of32 (1065353216)))
  **  (output_read_loan W OB (output + (4 * sizeof(FLOAT))) (of32 (1065353216)) )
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
