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

(*----- Function qcp_lane8 -----*)

Definition qcp_lane8_safety_wit_1 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((( &( "w" ) )) # UInt64  |-> w_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
|--
  “ ((8 * k_pre ) <= 63) ” 
  &&  “ (0 <= (8 * k_pre )) ”
.

Definition qcp_lane8_safety_wit_2 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((( &( "w" ) )) # UInt64  |-> w_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
|--
  “ ((8 * k_pre ) <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= (8 * k_pre )) ”
.

Definition qcp_lane8_safety_wit_3 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((( &( "w" ) )) # UInt64  |-> w_pre)
  **  ((( &( "k" ) )) # Int  |-> k_pre)
|--
  “ (8 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 8) ”
.

Definition qcp_lane8_return_wit_1 := 
(
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  TT && emp 
|--
  “ ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) = (lane8 (w_pre) (k_pre))) ” 
  &&  “ ((-128) <= (signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8))) ” 
  &&  “ ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) <= 127) ”
  &&  emp
) \/
(
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  TT && emp 
|--
  “ ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) <= 127) ” 
  &&  “ ((-128) <= (signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8))) ” 
  &&  “ ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) = (lane8 (w_pre) (k_pre))) ”
  &&  emp
).

Definition qcp_lane8_return_wit_1_split_goal_1 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) <= 127)
.

Definition qcp_lane8_return_wit_1_split_goal_2 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((-128) <= (signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)))
.

Definition qcp_lane8_return_wit_1_split_goal_3 := 
forall (k_pre: Z) (w_pre: Z) (PreH1 : (0 <= k_pre)) (PreH2 : (k_pre < 8)) ,
  ((signed_last_nbits ((Z.shiftr w_pre (8 * k_pre ))) (8)) = (lane8 (w_pre) (k_pre)))
.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_qcp_lane8_safety_wit_1 : qcp_lane8_safety_wit_1.
Axiom proof_of_qcp_lane8_safety_wit_2 : qcp_lane8_safety_wit_2.
Axiom proof_of_qcp_lane8_safety_wit_3 : qcp_lane8_safety_wit_3.
Axiom proof_of_qcp_lane8_return_wit_1 : qcp_lane8_return_wit_1.

End VC_Correct.
