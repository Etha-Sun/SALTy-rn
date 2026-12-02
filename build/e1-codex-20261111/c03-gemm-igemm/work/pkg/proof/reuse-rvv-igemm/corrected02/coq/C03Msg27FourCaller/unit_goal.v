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
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.

(*----- Function four_probe -----*)

Definition four_probe_safety_wit_1 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "va3" ) )) # Float  |->_)
  **  ((( &( "va2" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va1" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va0" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition four_probe_safety_wit_2 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "va2" ) )) # Float  |->_)
  **  ((( &( "va1" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va0" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition four_probe_safety_wit_3 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "va1" ) )) # Float  |->_)
  **  ((( &( "va0" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition four_probe_safety_wit_4 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "va0" ) )) # Float  |->_)
  **  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition four_probe_return_wit_1 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH6 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH7 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH8 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH9 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH10 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH11 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
  &&  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
.

Definition four_probe_partial_solve_wit_1_pure := 
(
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH2 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH3 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ”
) \/
(
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH2 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH3 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ”
).

Definition four_probe_partial_solve_wit_1_pure_split_goal_1 := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH2 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH3 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ”
.

Definition four_probe_partial_solve_wit_1_aux := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH2 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH3 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
  &&  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
.

Definition four_probe_partial_solve_wit_1 := four_probe_partial_solve_wit_1_pure -> four_probe_partial_solve_wit_1_aux.

Definition four_probe_partial_solve_wit_2_pure := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  ((( &( "va3" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va2" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va1" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "va0" ) )) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  ((( &( "a0" ) )) # Ptr  |-> a0_pre)
  **  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
.

Definition four_probe_partial_solve_wit_2_aux := 
forall (a0_pre: Z) (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) (PreH5 : (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH6 : ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH7 : (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ” 
  &&  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ” 
  &&  “ (0 <= ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
  &&  (((a0_pre + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0_pre + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0_pre - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
.

Definition four_probe_partial_solve_wit_2 := four_probe_partial_solve_wit_2_pure -> four_probe_partial_solve_wit_2_aux.

Definition four_probe_which_implies_wit_1 := 
(
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
  &&  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
) \/
(
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
).

Definition four_probe_which_implies_wit_1_split_goal_spatial := 
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
|--
  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
.

Definition four_probe_which_implies_wit_2 := 
(
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  “ ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 )) ” 
  &&  “ (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ” 
  &&  “ ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 )) ” 
  &&  “ (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0) ”
  &&  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
) \/
(
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
).

Definition four_probe_which_implies_wit_2_split_goal_spatial := 
forall (p: Z) (KS: Z) (KC: Z) (Refs: (@list input_reference)) (Blocks: (@list input_block)) (a0: Z) (PreH1 : ((Zlength ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) = (KC ÷ 4 ))) (PreH2 : (0 <= ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ))) (PreH3 : ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) <= (KC ÷ 4 ))) (PreH4 : (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) % ( 4 ) ) = 0)) ,
  (((a0 + (0 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 0 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (1 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 1 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (2 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 2 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (((a0 + (3 * sizeof(FLOAT)))) # Float  |-> (Znth ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 3 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p )))) (fp32_zero)))
  **  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) (sublist (0) (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
  **  (FloatArray.full ((input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) + (4 * (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) ) ((KC ÷ 4 ) - (((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 ) ) (sublist ((((a0 - (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) ) ÷ 4 ) + 4 )) ((KC ÷ 4 )) ((input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))))) )
|--
  (FloatArray.full (input_address (Blocks) (Refs) (((KS ÷ 8 ) - p ))) (KC ÷ 4 ) (input_window (Blocks) (Refs) ((KC ÷ 4 )) (((KS ÷ 8 ) - p ))) )
.

Module Type VC_Correct.

Include exact_array_Strategy_Correct.
Include neon_array_Strategy_Correct.

Axiom proof_of_four_probe_safety_wit_1 : four_probe_safety_wit_1.
Axiom proof_of_four_probe_safety_wit_2 : four_probe_safety_wit_2.
Axiom proof_of_four_probe_safety_wit_3 : four_probe_safety_wit_3.
Axiom proof_of_four_probe_safety_wit_4 : four_probe_safety_wit_4.
Axiom proof_of_four_probe_return_wit_1 : four_probe_return_wit_1.
Axiom proof_of_four_probe_partial_solve_wit_1_pure : four_probe_partial_solve_wit_1_pure.
Axiom proof_of_four_probe_partial_solve_wit_1 : four_probe_partial_solve_wit_1.
Axiom proof_of_four_probe_partial_solve_wit_2_pure : four_probe_partial_solve_wit_2_pure.
Axiom proof_of_four_probe_partial_solve_wit_2 : four_probe_partial_solve_wit_2.
Axiom proof_of_four_probe_which_implies_wit_1 : four_probe_which_implies_wit_1.
Axiom proof_of_four_probe_which_implies_wit_2 : four_probe_which_implies_wit_2.

End VC_Correct.
