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
Require Import RmaxRvv256.Model.
Local Open Scope sac.
From RmaxRvv Require Import rmax_char_strategy_goal.
From RmaxRvv Require Import rmax_char_strategy_proof.
From RmaxRvv Require Import mod1_strategy_goal.
From RmaxRvv Require Import mod1_strategy_proof.

(*----- Function qcp_p_vmax_vv_i8m8_tu -----*)

Definition qcp_p_vmax_vv_i8m8_tu_safety_wit_1 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (PreH1 : (qcp_a0_pre = qcp_a1_pre)) (PreH2 : (0 <= qcp_a3_pre)) (PreH3 : (qcp_a3_pre <= 256)) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # Ptr  |-> qcp_a2_pre)
  **  ((( &( "qcp_a3" ) )) # UInt64  |-> qcp_a3_pre)
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vmax_vv_i8m8_tu_safety_wit_2 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (0 <= i)) (PreH2 : (i <= 256)) (PreH3 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH4 : ((0 % ( 1 ) ) = 0)) (PreH5 : (qcp_a0_pre = qcp_a1_pre)) (PreH6 : (0 <= qcp_a3_pre)) (PreH7 : (qcp_a3_pre <= 256)) ,
  ((( &( "i" ) )) # UInt64  |-> i)
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # Ptr  |-> qcp_a1_pre)
  **  ((( &( "qcp_a2" ) )) # Ptr  |-> qcp_a2_pre)
  **  ((( &( "qcp_a3" ) )) # UInt64  |-> qcp_a3_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_1 := 
(
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (PreH1 : (qcp_a0_pre = qcp_a1_pre)) (PreH2 : (0 <= qcp_a3_pre)) (PreH3 : (qcp_a3_pre <= 256)) ,
  (CharArray.undef_full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 0 (sublist (0) (0) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 0 256 )
) \/
(
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (PreH1 : (qcp_a0_pre = qcp_a1_pre)) (PreH2 : (0 <= qcp_a3_pre)) (PreH3 : (qcp_a3_pre <= 256)) ,
  TT && emp 
|--
  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((sublist (0) (0) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) = (@nil Z)) ”
  &&  emp
).

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_1_split_goal_1 := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (PreH1 : (qcp_a0_pre = qcp_a1_pre)) (PreH2 : (0 <= qcp_a3_pre)) (PreH3 : (qcp_a3_pre <= 256)) ,
  ((qcp_a3_pre % ( 1 ) ) = 0)
.

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_1_split_goal_2 := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (PreH1 : (qcp_a0_pre = qcp_a1_pre)) (PreH2 : (0 <= qcp_a3_pre)) (PreH3 : (qcp_a3_pre <= 256)) ,
  ((sublist (0) (0) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) = (@nil Z))
.

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1 := 
(
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) > (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i Y 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
) \/
(
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) > (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i Y 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ”
  &&  emp
).

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1_split_goal_1 := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) > (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i Y 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))))
.

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2 := 
(
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) <= (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
) \/
(
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) <= (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ”
  &&  emp
).

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2_split_goal_1 := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) <= (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))))
.

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3 := 
(
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= qcp_a3_pre)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (qcp_a0_pre = qcp_a1_pre)) (PreH10 : (0 <= qcp_a3_pre)) (PreH11 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
) \/
(
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= qcp_a3_pre)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (qcp_a0_pre = qcp_a1_pre)) (PreH10 : (0 <= qcp_a3_pre)) (PreH11 : (qcp_a3_pre <= 256)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ”
  &&  emp
).

Definition qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3_split_goal_1 := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= qcp_a3_pre)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (qcp_a0_pre = qcp_a1_pre)) (PreH10 : (0 <= qcp_a3_pre)) (PreH11 : (qcp_a3_pre <= 256)) ,
  ((app ((sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y))))) ((cons ((Znth i M 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))))
.

Definition qcp_p_vmax_vv_i8m8_tu_return_wit_1 := 
(
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a0_pre = qcp_a1_pre)) (PreH7 : (0 <= qcp_a3_pre)) (PreH8 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 (vmax_tu_list (qcp_a3_pre) (M) (Y)) )
) \/
(
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a0_pre = qcp_a1_pre)) (PreH7 : (0 <= qcp_a3_pre)) (PreH8 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
|--
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 (vmax_tu_list (qcp_a3_pre) (M) (Y)) )
).

Definition qcp_p_vmax_vv_i8m8_tu_return_wit_1_split_goal_spatial := 
forall (qcp_a3_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a0_pre = qcp_a1_pre)) (PreH7 : (0 <= qcp_a3_pre)) (PreH8 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
|--
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 (vmax_tu_list (qcp_a3_pre) (M) (Y)) )
.

Definition qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i < 256)) (PreH2 : (0 <= i)) (PreH3 : (i <= 256)) (PreH4 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (qcp_a0_pre = qcp_a1_pre)) (PreH7 : (0 <= qcp_a3_pre)) (PreH8 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (((&((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |-> (Znth i M 0))
  **  (CharArray.missing_i &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") i 0 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
.

Definition qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i < qcp_a3_pre)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (qcp_a0_pre = qcp_a1_pre)) (PreH10 : (0 <= qcp_a3_pre)) (PreH11 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ (i < qcp_a3_pre) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (((&((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |-> (Znth i Y 0))
  **  (CharArray.missing_i &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") i 0 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
.

Definition qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) > (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ ((Znth i Y 0) > (Znth i M 0)) ” 
  &&  “ (i < qcp_a3_pre) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i i 256 )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
.

Definition qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : ((Znth i Y 0) <= (Znth i M 0))) (PreH2 : (i < qcp_a3_pre)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (0 <= 256)) (PreH5 : (i < 256)) (PreH6 : (0 <= i)) (PreH7 : (i <= 256)) (PreH8 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (qcp_a0_pre = qcp_a1_pre)) (PreH11 : (0 <= qcp_a3_pre)) (PreH12 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ ((Znth i Y 0) <= (Znth i M 0)) ” 
  &&  “ (i < qcp_a3_pre) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i i 256 )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
.

Definition qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5 := 
forall (qcp_a3_pre: Z) (qcp_a2_pre: Z) (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (Y: (@list Z)) (M: (@list Z)) (i: Z) (PreH1 : (i >= qcp_a3_pre)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (0 <= 256)) (PreH4 : (i < 256)) (PreH5 : (0 <= i)) (PreH6 : (i <= 256)) (PreH7 : ((qcp_a3_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (qcp_a0_pre = qcp_a1_pre)) (PreH10 : (0 <= qcp_a3_pre)) (PreH11 : (qcp_a3_pre <= 256)) ,
  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ (i >= qcp_a3_pre) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (0 <= 256) ” 
  &&  “ (i < 256) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((qcp_a3_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (qcp_a0_pre = qcp_a1_pre) ” 
  &&  “ (0 <= qcp_a3_pre) ” 
  &&  “ (qcp_a3_pre <= 256) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i i 256 )
  **  (CharArray.full &((qcp_a1_pre)  # "vint8m8_t" ->ₛ "s") 256 M )
  **  (CharArray.full &((qcp_a2_pre)  # "vint8m8_t" ->ₛ "s") 256 Y )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) ((vmax_tu_list (qcp_a3_pre) (M) (Y)))) )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_1 : qcp_p_vmax_vv_i8m8_tu_safety_wit_1.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_safety_wit_2 : qcp_p_vmax_vv_i8m8_tu_safety_wit_2.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_1.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_1.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_2.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3 : qcp_p_vmax_vv_i8m8_tu_entail_wit_2_3.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_return_wit_1 : qcp_p_vmax_vv_i8m8_tu_return_wit_1.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_1.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_2.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_3.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_4.
Axiom proof_of_qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5 : qcp_p_vmax_vv_i8m8_tu_partial_solve_wit_5.

End VC_Correct.
