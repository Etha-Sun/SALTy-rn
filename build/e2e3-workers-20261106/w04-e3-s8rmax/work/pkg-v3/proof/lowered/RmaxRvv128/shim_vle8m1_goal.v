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
Require Import RmaxRvv128.Model.
Local Open Scope sac.
From RmaxRvv Require Import rmax_char_strategy_goal.
From RmaxRvv Require Import rmax_char_strategy_proof.
From RmaxRvv Require Import mod1_strategy_goal.
From RmaxRvv Require Import mod1_strategy_proof.

(*----- Function qcp_p_vle8_v_i8m1 -----*)

Definition qcp_p_vle8_v_i8m1_safety_wit_1 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (PreH1 : (qcp_a1_pre = 1)) ,
  ((( &( "v" ) )) # Char  |-> x)
  **  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # UInt64  |-> qcp_a1_pre)
  **  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 16 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vle8_v_i8m1_safety_wit_2 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 16)) (PreH3 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH4 : ((0 % ( 1 ) ) = 0)) (PreH5 : (qcp_a1_pre = 1)) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "v" ) )) # Char  |-> x)
  **  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i (repeat_Z (x) (i)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i 16 )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # UInt64  |-> qcp_a1_pre)
|--
  “ (16 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 16) ”
.

Definition qcp_p_vle8_v_i8m1_entail_wit_1 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (PreH1 : (qcp_a1_pre = 1)) ,
  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 16 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 16) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a1_pre = 1) ”
  &&  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 0 (repeat_Z (x) (0)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 0 16 )
) \/
(
forall (qcp_a1_pre: Z) (x: Z) (PreH1 : (qcp_a1_pre = 1)) ,
  TT && emp 
|--
  “ ((repeat_Z (x) (0)) = (@nil Z)) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m1_entail_wit_1_split_goal_1 := 
forall (qcp_a1_pre: Z) (x: Z) (PreH1 : (qcp_a1_pre = 1)) ,
  ((repeat_Z (x) (0)) = (@nil Z))
.

Definition qcp_p_vle8_v_i8m1_entail_wit_2 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (i < 16)) (PreH3 : (0 <= i)) (PreH4 : (i <= 16)) (PreH5 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH6 : ((0 % ( 1 ) ) = 0)) (PreH7 : (qcp_a1_pre = 1)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i + 1 ) (app ((repeat_Z (x) (i))) ((cons (x) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i + 1 ) 16 )
  **  ((qcp_a0_pre) # Char  |-> x)
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 16) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a1_pre = 1) ”
  &&  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i + 1 ) (repeat_Z (x) ((i + 1 ))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i + 1 ) 16 )
) \/
(
forall (qcp_a1_pre: Z) (x: Z) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (i < 16)) (PreH3 : (0 <= i)) (PreH4 : (i <= 16)) (PreH5 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH6 : ((0 % ( 1 ) ) = 0)) (PreH7 : (qcp_a1_pre = 1)) ,
  TT && emp 
|--
  “ ((app ((repeat_Z (x) (i))) ((cons (x) ((@nil Z))))) = (repeat_Z (x) ((i + 1 )))) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m1_entail_wit_2_split_goal_1 := 
forall (qcp_a1_pre: Z) (x: Z) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (i < 16)) (PreH3 : (0 <= i)) (PreH4 : (i <= 16)) (PreH5 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH6 : ((0 % ( 1 ) ) = 0)) (PreH7 : (qcp_a1_pre = 1)) ,
  ((app ((repeat_Z (x) (i))) ((cons (x) ((@nil Z))))) = (repeat_Z (x) ((i + 1 ))))
.

Definition qcp_p_vle8_v_i8m1_return_wit_1 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (i: Z) (PreH1 : (i >= 16)) (PreH2 : (0 <= i)) (PreH3 : (i <= 16)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a1_pre = 1)) ,
  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i (repeat_Z (x) (i)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i 16 )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (16 - 1 )) ”
  &&  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 16 (cons (x) (T)) )
) \/
(
forall (qcp_a1_pre: Z) (qcp_r_pre: Z) (x: Z) (i: Z) (PreH1 : (i >= 16)) (PreH2 : (0 <= i)) (PreH3 : (i <= 16)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a1_pre = 1)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i (repeat_Z (x) (i)) )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (16 - 1 )) ”
  &&  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 16 (cons (x) (T)) )
).

Definition qcp_p_vle8_v_i8m1_partial_solve_wit_1 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (x: Z) (i: Z) (PreH1 : (i < 16)) (PreH2 : (0 <= i)) (PreH3 : (i <= 16)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a1_pre = 1)) ,
  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i (repeat_Z (x) (i)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i 16 )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i < 16) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 16) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a1_pre = 1) ”
  &&  (((&((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i i 16 )
  **  ((qcp_a0_pre) # Char  |-> x)
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i (repeat_Z (x) (i)) )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_vle8_v_i8m1_safety_wit_1 : qcp_p_vle8_v_i8m1_safety_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m1_safety_wit_2 : qcp_p_vle8_v_i8m1_safety_wit_2.
Axiom proof_of_qcp_p_vle8_v_i8m1_entail_wit_1 : qcp_p_vle8_v_i8m1_entail_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m1_entail_wit_2 : qcp_p_vle8_v_i8m1_entail_wit_2.
Axiom proof_of_qcp_p_vle8_v_i8m1_return_wit_1 : qcp_p_vle8_v_i8m1_return_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m1_partial_solve_wit_1 : qcp_p_vle8_v_i8m1_partial_solve_wit_1.

End VC_Correct.
