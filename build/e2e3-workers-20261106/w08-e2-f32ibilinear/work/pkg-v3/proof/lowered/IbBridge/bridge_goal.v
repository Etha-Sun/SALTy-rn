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
Require Import IbSpec.IbSpec.
Require Import VektoSpec.Observation.
Local Open Scope sac.
From IbStrat Require Import float_array_strategy_goal.
From IbStrat Require Import float_array_strategy_proof.
From IbStrat Require Import ptr_array_strategy_goal.
From IbStrat Require Import ptr_array_strategy_proof.

(*----- Function equivalent -----*)

Definition equivalent_return_wit_1 := 
(
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (weights_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
|--
  EX (R1: (@list fp32))  (R2: (@list fp32)) ,
  “ (outputs_related R1 R2 ) ”
  &&  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) R1 )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) R2 )
) \/
(
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (input_offset_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  TT && emp 
|--
  “ (outputs_related (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) ) ”
  &&  emp
).

Definition equivalent_return_wit_1_split_goal_1 := 
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (input_offset_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  (outputs_related (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
.

Definition equivalent_partial_solve_wit_1_pure := 
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (weights_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  ((( &( "output_pixels" ) )) # UInt64  |-> output_pixels_pre)
  **  ((( &( "channels" ) )) # UInt64  |-> channels_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "input_offset" ) )) # UInt64  |-> input_offset_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "out_sse" ) )) # Ptr  |-> out_sse_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((( &( "output_increment" ) )) # UInt64  |-> output_increment_pre)
  **  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) Out )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_sse_pre) ” 
  &&  “ ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64) ”
.

Definition equivalent_partial_solve_wit_1_aux := 
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (weights_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) Out )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_sse_pre) ” 
  &&  “ ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_sse_pre) ” 
  &&  “ ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64) ” 
  &&  “ (0 <= out_rvv_pre) ” 
  &&  “ ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64) ”
  &&  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) Out )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
.

Definition equivalent_partial_solve_wit_1 := equivalent_partial_solve_wit_1_pure -> equivalent_partial_solve_wit_1_aux.

Definition equivalent_partial_solve_wit_2_pure := 
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (weights_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
  **  ((( &( "output_pixels" ) )) # UInt64  |-> output_pixels_pre)
  **  ((( &( "channels" ) )) # UInt64  |-> channels_pre)
  **  ((( &( "input" ) )) # Ptr  |-> input_pre)
  **  ((( &( "input_offset" ) )) # UInt64  |-> input_offset_pre)
  **  ((( &( "weights" ) )) # Ptr  |-> weights_pre)
  **  ((( &( "out_sse" ) )) # Ptr  |-> out_sse_pre)
  **  ((( &( "out_rvv" ) )) # Ptr  |-> out_rvv_pre)
  **  ((( &( "output_increment" ) )) # UInt64  |-> output_increment_pre)
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_rvv_pre) ” 
  &&  “ ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64) ”
.

Definition equivalent_partial_solve_wit_2_aux := 
forall (output_increment_pre: Z) (out_rvv_pre: Z) (out_sse_pre: Z) (weights_pre: Z) (input_offset_pre: Z) (input_pre: Z) (channels_pre: Z) (output_pixels_pre: Z) (fb: Z) (Out: (@list fp32)) (W: (@list fp32)) (F: (@list fp32)) (T: (@list Z)) (PreH1 : (0 < output_pixels_pre)) (PreH2 : (output_pixels_pre <= two62)) (PreH3 : (0 < channels_pre)) (PreH4 : ((channels_pre % ( 4 ) ) = 0)) (PreH5 : ((output_increment_pre % ( 4 ) ) = 0)) (PreH6 : ((Zlength (T)) = (4 * output_pixels_pre ))) (PreH7 : ((Zlength (W)) = (2 * output_pixels_pre ))) (PreH8 : (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) )) (PreH9 : (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre )) (PreH10 : (0 <= fb)) (PreH11 : ((fb + (4 * (Zlength (F)) ) ) <= two64)) (PreH12 : (0 <= out_sse_pre)) (PreH13 : ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64)) (PreH14 : (0 <= out_rvv_pre)) (PreH15 : ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64)) ,
  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
|--
  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_rvv_pre) ” 
  &&  “ ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64) ” 
  &&  “ (0 < output_pixels_pre) ” 
  &&  “ (output_pixels_pre <= two62) ” 
  &&  “ (0 < channels_pre) ” 
  &&  “ ((channels_pre % ( 4 ) ) = 0) ” 
  &&  “ ((output_increment_pre % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength (T)) = (4 * output_pixels_pre )) ” 
  &&  “ ((Zlength (W)) = (2 * output_pixels_pre )) ” 
  &&  “ (ib_geom (channels_pre ÷ 4 ) (output_increment_pre ÷ 4 ) output_pixels_pre (Zlength (Out)) ) ” 
  &&  “ (ib_rows_ok T input_offset_pre fb (channels_pre ÷ 4 ) (Zlength (F)) output_pixels_pre ) ” 
  &&  “ (0 <= fb) ” 
  &&  “ ((fb + (4 * (Zlength (F)) ) ) <= two64) ” 
  &&  “ (0 <= out_sse_pre) ” 
  &&  “ ((out_sse_pre + (4 * (Zlength (Out)) ) ) <= two64) ” 
  &&  “ (0 <= out_rvv_pre) ” 
  &&  “ ((out_rvv_pre + (4 * (Zlength (Out)) ) ) <= two64) ”
  &&  (PtrArray.full input_pre (4 * output_pixels_pre ) T )
  **  (FloatArray.full weights_pre (2 * output_pixels_pre ) W )
  **  (InFloatArray.full fb (Zlength (F)) F )
  **  (OutFloatArray.full out_rvv_pre (Zlength (Out)) Out )
  **  (OutFloatArray.full out_sse_pre (Zlength (Out)) (ib_run (T) (F) (W) (Out) (input_offset_pre) (fb) ((channels_pre ÷ 4 )) ((output_increment_pre ÷ 4 )) (output_pixels_pre)) )
.

Definition equivalent_partial_solve_wit_2 := equivalent_partial_solve_wit_2_pure -> equivalent_partial_solve_wit_2_aux.

Module Type VC_Correct.

Include float_array_Strategy_Correct.
Include ptr_array_Strategy_Correct.

Axiom proof_of_equivalent_return_wit_1 : equivalent_return_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_1_pure : equivalent_partial_solve_wit_1_pure.
Axiom proof_of_equivalent_partial_solve_wit_1 : equivalent_partial_solve_wit_1.
Axiom proof_of_equivalent_partial_solve_wit_2_pure : equivalent_partial_solve_wit_2_pure.
Axiom proof_of_equivalent_partial_solve_wit_2 : equivalent_partial_solve_wit_2.

End VC_Correct.
