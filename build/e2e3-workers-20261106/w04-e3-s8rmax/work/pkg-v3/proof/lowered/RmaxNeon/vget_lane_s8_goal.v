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
Require Import RmaxSpec.RmaxSpec.
Require Import RmaxNeon.Model.
Local Open Scope sac.
From RmaxNeon Require Import byte_arrays_strategy_goal.
From RmaxNeon Require Import byte_arrays_strategy_proof.

(*----- Function vget_lane_s8 -----*)

Definition vget_lane_s8_safety_wit_1 := 
forall (lane_pre: Z) (v_pre: Z) (PreH1 : (lane_pre = 0)) ,
  ((( &( "v" ) )) # UInt64  |-> v_pre)
  **  ((( &( "lane" ) )) # Int  |-> lane_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vget_lane_s8_return_wit_1 := 
forall (lane_pre: Z) (v_pre: Z) (retval: Z) (PreH1 : (retval = (lane8 (v_pre) (0)))) (PreH2 : ((-128) <= retval)) (PreH3 : (retval <= 127)) (PreH4 : (lane_pre = 0)) ,
  TT && emp 
|--
  “ (retval = (lane8 (v_pre) (0))) ”
  &&  emp
.

Definition vget_lane_s8_partial_solve_wit_1_pure := 
forall (lane_pre: Z) (v_pre: Z) (PreH1 : (lane_pre = 0)) ,
  ((( &( "v" ) )) # UInt64  |-> v_pre)
  **  ((( &( "lane" ) )) # Int  |-> lane_pre)
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ”
.

Definition vget_lane_s8_partial_solve_wit_1_aux := 
forall (lane_pre: Z) (PreH1 : (lane_pre = 0)) ,
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ” 
  &&  “ (lane_pre = 0) ”
  &&  emp
.

Definition vget_lane_s8_partial_solve_wit_1 := vget_lane_s8_partial_solve_wit_1_pure -> vget_lane_s8_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_vget_lane_s8_safety_wit_1 : vget_lane_s8_safety_wit_1.
Axiom proof_of_vget_lane_s8_return_wit_1 : vget_lane_s8_return_wit_1.
Axiom proof_of_vget_lane_s8_partial_solve_wit_1_pure : vget_lane_s8_partial_solve_wit_1_pure.
Axiom proof_of_vget_lane_s8_partial_solve_wit_1 : vget_lane_s8_partial_solve_wit_1.

End VC_Correct.
