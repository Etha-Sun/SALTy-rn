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
Require Import RmaxRvv.Lanes.
Require Import RmaxRvv512.Model.
Local Open Scope sac.
From RmaxRvv Require Import rmax_char_strategy_goal.
From RmaxRvv Require Import rmax_char_strategy_proof.
From RmaxRvv Require Import mod1_strategy_goal.
From RmaxRvv Require Import mod1_strategy_proof.

(*----- Function qcp_p_copy_vint8m8_t -----*)

Definition qcp_p_copy_vint8m8_t_safety_wit_1 := 
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a" ) )) # Ptr  |-> qcp_a_pre)
  **  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 W )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_copy_vint8m8_t_safety_wit_2 := 
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 512)) (PreH3 : ((0 % ( 1 ) ) = 0)) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a" ) )) # Ptr  |-> qcp_a_pre)
|--
  “ (512 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 512) ”
.

Definition qcp_p_copy_vint8m8_t_entail_wit_1 := 
(
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) ,
  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 W )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ”
  &&  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (0) (V))) ((sublist (0) (512) (W)))) )
) \/
(
forall (W: (@list Z)) (V: (@list Z)) ,
  TT && emp 
|--
  “ (W = (app ((sublist (0) (0) (V))) ((sublist (0) (512) (W))))) ”
  &&  emp
).

Definition qcp_p_copy_vint8m8_t_entail_wit_1_split_goal_1 := 
forall (W: (@list Z)) (V: (@list Z)) ,
  (W = (app ((sublist (0) (0) (V))) ((sublist (0) (512) (W)))))
.

Definition qcp_p_copy_vint8m8_t_entail_wit_2 := 
(
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (i < 512)) (PreH4 : (0 <= i)) (PreH5 : (i <= 512)) (PreH6 : ((0 % ( 1 ) ) = 0)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (replace_Znth (i) ((Znth i V 0)) ((app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))))) )
  **  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 512) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ”
  &&  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) ((i + 1 )) (V))) ((sublist ((i + 1 )) (512) (W)))) )
) \/
(
forall (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (i < 512)) (PreH4 : (0 <= i)) (PreH5 : (i <= 512)) (PreH6 : ((0 % ( 1 ) ) = 0)) ,
  TT && emp 
|--
  “ ((replace_Znth (i) ((Znth i V 0)) ((app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))))) = (app ((sublist (0) ((i + 1 )) (V))) ((sublist ((i + 1 )) (512) (W))))) ”
  &&  emp
).

Definition qcp_p_copy_vint8m8_t_entail_wit_2_split_goal_1 := 
forall (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (i < 512)) (PreH4 : (0 <= i)) (PreH5 : (i <= 512)) (PreH6 : ((0 % ( 1 ) ) = 0)) ,
  ((replace_Znth (i) ((Znth i V 0)) ((app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))))) = (app ((sublist (0) ((i + 1 )) (V))) ((sublist ((i + 1 )) (512) (W)))))
.

Definition qcp_p_copy_vint8m8_t_return_wit_1 := 
(
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : (i >= 512)) (PreH2 : (0 <= i)) (PreH3 : (i <= 512)) (PreH4 : ((0 % ( 1 ) ) = 0)) ,
  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
|--
  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
) \/
(
forall (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : (i >= 512)) (PreH2 : (0 <= i)) (PreH3 : (i <= 512)) (PreH4 : ((0 % ( 1 ) ) = 0)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) = V) ”
  &&  emp
).

Definition qcp_p_copy_vint8m8_t_return_wit_1_split_goal_1 := 
forall (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : (i >= 512)) (PreH2 : (0 <= i)) (PreH3 : (i <= 512)) (PreH4 : ((0 % ( 1 ) ) = 0)) ,
  ((app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) = V)
.

Definition qcp_p_copy_vint8m8_t_partial_solve_wit_1 := 
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : (i < 512)) (PreH2 : (0 <= i)) (PreH3 : (i <= 512)) (PreH4 : ((0 % ( 1 ) ) = 0)) ,
  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (i < 512) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 512) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ”
  &&  (((&((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |-> (Znth i V 0))
  **  (CharArray.missing_i &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") i 0 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
.

Definition qcp_p_copy_vint8m8_t_partial_solve_wit_2 := 
forall (qcp_a_pre: Z) (qcp_r_pre: Z) (W: (@list Z)) (V: (@list Z)) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (i < 512)) (PreH4 : (0 <= i)) (PreH5 : (i <= 512)) (PreH6 : ((0 % ( 1 ) ) = 0)) ,
  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (i < 512) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 512) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 0 512 (app ((sublist (0) (i) (V))) ((sublist (i) (512) (W)))) )
  **  (CharArray.full &((qcp_a_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_copy_vint8m8_t_safety_wit_1 : qcp_p_copy_vint8m8_t_safety_wit_1.
Axiom proof_of_qcp_p_copy_vint8m8_t_safety_wit_2 : qcp_p_copy_vint8m8_t_safety_wit_2.
Axiom proof_of_qcp_p_copy_vint8m8_t_entail_wit_1 : qcp_p_copy_vint8m8_t_entail_wit_1.
Axiom proof_of_qcp_p_copy_vint8m8_t_entail_wit_2 : qcp_p_copy_vint8m8_t_entail_wit_2.
Axiom proof_of_qcp_p_copy_vint8m8_t_return_wit_1 : qcp_p_copy_vint8m8_t_return_wit_1.
Axiom proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_1 : qcp_p_copy_vint8m8_t_partial_solve_wit_1.
Axiom proof_of_qcp_p_copy_vint8m8_t_partial_solve_wit_2 : qcp_p_copy_vint8m8_t_partial_solve_wit_2.

End VC_Correct.
