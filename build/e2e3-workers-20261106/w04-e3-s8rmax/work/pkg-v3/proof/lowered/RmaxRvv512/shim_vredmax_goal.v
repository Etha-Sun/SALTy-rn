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

(*----- Function qcp_p_vredmax -----*)

Definition qcp_p_vredmax_safety_wit_1 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : (0 < qcp_a2_pre)) (PreH2 : (qcp_a2_pre <= 512)) ,
  ((( &( "acc" ) )) # Char  |->_)
  **  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # UInt64  |-> qcp_a2_pre)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vredmax_safety_wit_2 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (0 < qcp_a2_pre)) (PreH4 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  ((( &( "acc" ) )) # Char  |-> (Znth 0 B 0))
  **  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # UInt64  |-> qcp_a2_pre)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vredmax_safety_wit_3 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i >= qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  ((( &( "acc" ) )) # Char  |-> acc)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # UInt64  |-> qcp_a2_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vredmax_safety_wit_4 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : (0 <= i_2)) (PreH2 : (i_2 <= 64)) (PreH3 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH4 : (i >= qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  ((( &( "i" ) )) # UInt64  |-> i_2)
  **  ((( &( "acc" ) )) # Char  |-> acc_2)
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 (repeat_Z (acc_2) (i_2)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 64 )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # UInt64  |-> qcp_a2_pre)
|--
  “ (64 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 64) ”
.

Definition qcp_p_vredmax_entail_wit_1 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (0 < qcp_a2_pre)) (PreH4 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= qcp_a2_pre) ” 
  &&  “ ((Znth 0 B 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (0) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
) \/
(
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (0 < qcp_a2_pre)) (PreH4 : (qcp_a2_pre <= 512)) ,
  TT && emp 
|--
  “ ((Znth 0 B 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (0) (V))))) ”
  &&  emp
).

Definition qcp_p_vredmax_entail_wit_1_split_goal_1 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH2 : (0 <= 512)) (PreH3 : (0 < qcp_a2_pre)) (PreH4 : (qcp_a2_pre <= 512)) ,
  ((Znth 0 B 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (0) (V)))))
.

Definition qcp_p_vredmax_entail_wit_2_1 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) > acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= qcp_a2_pre) ” 
  &&  “ ((Znth i V 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
) \/
(
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) > acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  TT && emp 
|--
  “ ((Znth i V 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V))))) ”
  &&  emp
).

Definition qcp_p_vredmax_entail_wit_2_1_split_goal_1 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) > acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  ((Znth i V 0) = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V)))))
.

Definition qcp_p_vredmax_entail_wit_2_2 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) <= acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= qcp_a2_pre) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
) \/
(
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) <= acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  TT && emp 
|--
  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V))))) ”
  &&  emp
).

Definition qcp_p_vredmax_entail_wit_2_2_split_goal_1 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : ((Znth i V 0) <= acc)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 64)) (PreH4 : (i < qcp_a2_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a2_pre)) (PreH7 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH10 : (0 <= 512)) (PreH11 : (0 < qcp_a2_pre)) (PreH12 : (qcp_a2_pre <= 512)) ,
  (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) ((i + 1 )) (V)))))
.

Definition qcp_p_vredmax_entail_wit_3 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i >= qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) ” 
  &&  “ (i >= qcp_a2_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a2_pre) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 0 (repeat_Z (acc) (0)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 0 64 )
) \/
(
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i >= qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  TT && emp 
|--
  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) ” 
  &&  “ ((repeat_Z (acc) (0)) = (@nil Z)) ”
  &&  emp
).

Definition qcp_p_vredmax_entail_wit_3_split_goal_1 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i >= qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))
.

Definition qcp_p_vredmax_entail_wit_3_split_goal_2 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i >= qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  ((repeat_Z (acc) (0)) = (@nil Z))
.

Definition qcp_p_vredmax_entail_wit_4 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= 64)) (PreH3 : (i_2 < 64)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= 64)) (PreH6 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH7 : (i >= qcp_a2_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= qcp_a2_pre)) (PreH10 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH11 : ((0 % ( 1 ) ) = 0)) (PreH12 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH13 : (0 <= 512)) (PreH14 : (0 < qcp_a2_pre)) (PreH15 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i_2 + 1 ) (app ((repeat_Z (acc_2) (i_2))) ((cons (acc_2) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i_2 + 1 ) 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= 64) ” 
  &&  “ (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) ” 
  &&  “ (i >= qcp_a2_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a2_pre) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i_2 + 1 ) (repeat_Z (acc_2) ((i_2 + 1 ))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") (i_2 + 1 ) 64 )
) \/
(
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= 64)) (PreH3 : (i_2 < 64)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= 64)) (PreH6 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH7 : (i >= qcp_a2_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= qcp_a2_pre)) (PreH10 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH11 : ((0 % ( 1 ) ) = 0)) (PreH12 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH13 : (0 <= 512)) (PreH14 : (0 < qcp_a2_pre)) (PreH15 : (qcp_a2_pre <= 512)) ,
  TT && emp 
|--
  “ ((app ((repeat_Z (acc_2) (i_2))) ((cons (acc_2) ((@nil Z))))) = (repeat_Z (acc_2) ((i_2 + 1 )))) ”
  &&  emp
).

Definition qcp_p_vredmax_entail_wit_4_split_goal_1 := 
forall (qcp_a2_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= 64)) (PreH3 : (i_2 < 64)) (PreH4 : (0 <= i_2)) (PreH5 : (i_2 <= 64)) (PreH6 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH7 : (i >= qcp_a2_pre)) (PreH8 : (0 <= i)) (PreH9 : (i <= qcp_a2_pre)) (PreH10 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH11 : ((0 % ( 1 ) ) = 0)) (PreH12 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH13 : (0 <= 512)) (PreH14 : (0 < qcp_a2_pre)) (PreH15 : (qcp_a2_pre <= 512)) ,
  ((app ((repeat_Z (acc_2) (i_2))) ((cons (acc_2) ((@nil Z))))) = (repeat_Z (acc_2) ((i_2 + 1 ))))
.

Definition qcp_p_vredmax_return_wit_1 := 
(
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : (i_2 >= 64)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= 64)) (PreH4 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH5 : (i >= qcp_a2_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a2_pre)) (PreH8 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= 512)) (PreH12 : (0 < qcp_a2_pre)) (PreH13 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 (repeat_Z (acc_2) (i_2)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 64 )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (64 - 1 )) ”
  &&  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 (cons ((rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) (T)) )
) \/
(
forall (qcp_a2_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : (i_2 >= 64)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= 64)) (PreH4 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH5 : (i >= qcp_a2_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a2_pre)) (PreH8 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= 512)) (PreH12 : (0 < qcp_a2_pre)) (PreH13 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 (repeat_Z (acc_2) (i_2)) )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (64 - 1 )) ”
  &&  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 (cons ((rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) (T)) )
).

Definition qcp_p_vredmax_partial_solve_wit_1 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (PreH1 : (0 < qcp_a2_pre)) (PreH2 : (qcp_a2_pre <= 512)) ,
  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (((&((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 B 0))
  **  (CharArray.missing_i &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 0 0 64 B )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
.

Definition qcp_p_vredmax_partial_solve_wit_2 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (PreH1 : (i < qcp_a2_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a2_pre)) (PreH4 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH7 : (0 <= 512)) (PreH8 : (0 < qcp_a2_pre)) (PreH9 : (qcp_a2_pre <= 512)) ,
  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (i < qcp_a2_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a2_pre) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (((&((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |-> (Znth i V 0))
  **  (CharArray.missing_i &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") i 0 512 V )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") 64 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
.

Definition qcp_p_vredmax_partial_solve_wit_3 := 
forall (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (B: (@list Z)) (V: (@list Z)) (acc: Z) (i: Z) (acc_2: Z) (i_2: Z) (PreH1 : (i_2 < 64)) (PreH2 : (0 <= i_2)) (PreH3 : (i_2 <= 64)) (PreH4 : (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V)))))) (PreH5 : (i >= qcp_a2_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a2_pre)) (PreH8 : (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V)))))) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : ((qcp_a2_pre % ( 1 ) ) = 0)) (PreH11 : (0 <= 512)) (PreH12 : (0 < qcp_a2_pre)) (PreH13 : (qcp_a2_pre <= 512)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 (repeat_Z (acc_2) (i_2)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 64 )
|--
  “ ((i_2 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 64) ” 
  &&  “ (i_2 < 64) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (i_2 <= 64) ” 
  &&  “ (acc_2 = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (qcp_a2_pre) (V))))) ” 
  &&  “ (i >= qcp_a2_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a2_pre) ” 
  &&  “ (acc = (rmax_fold ((Znth (0) (B) (0))) ((sublist (0) (i) (V))))) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ ((qcp_a2_pre % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 512) ” 
  &&  “ (0 < qcp_a2_pre) ” 
  &&  “ (qcp_a2_pre <= 512) ”
  &&  (((&((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") + (i_2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 i_2 64 )
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m8_t" ->ₛ "s") 512 V )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m1_t" ->ₛ "s") i_2 (repeat_Z (acc_2) (i_2)) )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_vredmax_safety_wit_1 : qcp_p_vredmax_safety_wit_1.
Axiom proof_of_qcp_p_vredmax_safety_wit_2 : qcp_p_vredmax_safety_wit_2.
Axiom proof_of_qcp_p_vredmax_safety_wit_3 : qcp_p_vredmax_safety_wit_3.
Axiom proof_of_qcp_p_vredmax_safety_wit_4 : qcp_p_vredmax_safety_wit_4.
Axiom proof_of_qcp_p_vredmax_entail_wit_1 : qcp_p_vredmax_entail_wit_1.
Axiom proof_of_qcp_p_vredmax_entail_wit_2_1 : qcp_p_vredmax_entail_wit_2_1.
Axiom proof_of_qcp_p_vredmax_entail_wit_2_2 : qcp_p_vredmax_entail_wit_2_2.
Axiom proof_of_qcp_p_vredmax_entail_wit_3 : qcp_p_vredmax_entail_wit_3.
Axiom proof_of_qcp_p_vredmax_entail_wit_4 : qcp_p_vredmax_entail_wit_4.
Axiom proof_of_qcp_p_vredmax_return_wit_1 : qcp_p_vredmax_return_wit_1.
Axiom proof_of_qcp_p_vredmax_partial_solve_wit_1 : qcp_p_vredmax_partial_solve_wit_1.
Axiom proof_of_qcp_p_vredmax_partial_solve_wit_2 : qcp_p_vredmax_partial_solve_wit_2.
Axiom proof_of_qcp_p_vredmax_partial_solve_wit_3 : qcp_p_vredmax_partial_solve_wit_3.

End VC_Correct.
