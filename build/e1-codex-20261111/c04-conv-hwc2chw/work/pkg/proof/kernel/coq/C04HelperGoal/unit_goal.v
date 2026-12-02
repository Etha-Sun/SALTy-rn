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
Require Import C04Join.JoinModel.
Local Open Scope sac.

(*----- Function doz -----*)

Definition doz_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre >= a_pre)) ,
  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition doz_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre < a_pre)) ,
  TT && emp 
|--
  “ ((a_pre - b_pre ) = (c_doz (a_pre) (b_pre))) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre < a_pre)) ,
  TT && emp 
|--
  “ ((a_pre - b_pre ) = (c_doz (a_pre) (b_pre))) ”
  &&  emp
).

Definition doz_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre < a_pre)) ,
  ((a_pre - b_pre ) = (c_doz (a_pre) (b_pre)))
.

Definition doz_return_wit_2 := 
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre >= a_pre)) ,
  TT && emp 
|--
  “ (0 = (c_doz (a_pre) (b_pre))) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre >= a_pre)) ,
  TT && emp 
|--
  “ (0 = (c_doz (a_pre) (b_pre))) ”
  &&  emp
).

Definition doz_return_wit_2_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (PreH1 : (b_pre >= a_pre)) ,
  (0 = (c_doz (a_pre) (b_pre)))
.

(*----- Function is_po2 -----*)

Definition is_po2_safety_wit_1 := 
forall (n_pre: Z) (PreH1 : (n_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_po2_safety_wit_2 := 
forall (n_pre: Z) (PreH1 : (n_pre = 0)) (PreH2 : (n_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
|--
  “ False ”
.

Definition is_po2_safety_wit_3 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 0)) (PreH2 : (n_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition is_po2_safety_wit_4 := 
forall (n_pre: Z) (PreH1 : (n_pre <> 0)) (PreH2 : (n_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition is_po2_safety_wit_5 := 
forall (n_pre: Z) (PreH1 : ((Z.land n_pre (n_pre - 1 )) <> 0)) (PreH2 : (n_pre <> 0)) (PreH3 : (n_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
|--
  “ False ”
.

Definition is_po2_return_wit_1 := 
forall (n_pre: Z) (PreH1 : ((Z.land n_pre (n_pre - 1 )) = 0)) (PreH2 : (n_pre <> 0)) (PreH3 : (n_pre = 4)) ,
  TT && emp 
|--
  “ (1 = 1) ”
  &&  emp
.

(*----- Function round_down_po2 -----*)

Definition round_down_po2_return_wit_1 := 
(
forall (q_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (q_pre = 4)) ,
  TT && emp 
|--
  “ ((Z.land n_pre (-q_pre)) = (c_round_down (n_pre) (q_pre))) ”
  &&  emp
) \/
(
forall (q_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (q_pre = 4)) ,
  TT && emp 
|--
  “ ((Z.land n_pre (-4)) = (c_round_down (n_pre) (4))) ”
  &&  emp
).

Definition round_down_po2_return_wit_1_split_goal_1 := 
forall (q_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (q_pre = 4)) ,
  ((Z.land n_pre (-4)) = (c_round_down (n_pre) (4)))
.

Definition round_down_po2_partial_solve_wit_1_pure := 
forall (q_pre: Z) (n_pre: Z) (PreH1 : (q_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "q" ) )) # UInt64  |-> q_pre)
|--
  “ (q_pre = 4) ”
.

Definition round_down_po2_partial_solve_wit_1_aux := 
forall (q_pre: Z) (PreH1 : (q_pre = 4)) ,
  TT && emp 
|--
  “ (q_pre = 4) ” 
  &&  “ (q_pre = 4) ”
  &&  emp
.

Definition round_down_po2_partial_solve_wit_1 := round_down_po2_partial_solve_wit_1_pure -> round_down_po2_partial_solve_wit_1_aux.

Definition round_down_po2_partial_solve_wit_2_pure := 
forall (q_pre: Z) (n_pre: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (q_pre = 4)) ,
  ((( &( "n" ) )) # UInt64  |-> n_pre)
  **  ((( &( "q" ) )) # UInt64  |-> q_pre)
|--
  “ (retval <> 0) ”
.

Definition round_down_po2_partial_solve_wit_2_aux := 
forall (q_pre: Z) (retval: Z) (PreH1 : (retval = 1)) (PreH2 : (q_pre = 4)) ,
  TT && emp 
|--
  “ (retval <> 0) ” 
  &&  “ (retval = 1) ” 
  &&  “ (q_pre = 4) ”
  &&  emp
.

Definition round_down_po2_partial_solve_wit_2 := round_down_po2_partial_solve_wit_2_pure -> round_down_po2_partial_solve_wit_2_aux.

Module Type VC_Correct.


Axiom proof_of_doz_safety_wit_1 : doz_safety_wit_1.
Axiom proof_of_doz_return_wit_1 : doz_return_wit_1.
Axiom proof_of_doz_return_wit_2 : doz_return_wit_2.
Axiom proof_of_is_po2_safety_wit_1 : is_po2_safety_wit_1.
Axiom proof_of_is_po2_safety_wit_2 : is_po2_safety_wit_2.
Axiom proof_of_is_po2_safety_wit_3 : is_po2_safety_wit_3.
Axiom proof_of_is_po2_safety_wit_4 : is_po2_safety_wit_4.
Axiom proof_of_is_po2_safety_wit_5 : is_po2_safety_wit_5.
Axiom proof_of_is_po2_return_wit_1 : is_po2_return_wit_1.
Axiom proof_of_round_down_po2_return_wit_1 : round_down_po2_return_wit_1.
Axiom proof_of_round_down_po2_partial_solve_wit_1_pure : round_down_po2_partial_solve_wit_1_pure.
Axiom proof_of_round_down_po2_partial_solve_wit_1 : round_down_po2_partial_solve_wit_1.
Axiom proof_of_round_down_po2_partial_solve_wit_2_pure : round_down_po2_partial_solve_wit_2_pure.
Axiom proof_of_round_down_po2_partial_solve_wit_2 : round_down_po2_partial_solve_wit_2.

End VC_Correct.
