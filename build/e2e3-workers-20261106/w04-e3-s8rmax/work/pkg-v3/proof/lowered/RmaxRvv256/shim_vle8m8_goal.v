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

(*----- Function qcp_p_vle8_v_i8m8 -----*)

Definition qcp_p_vle8_v_i8m8_safety_wit_1 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (PreH1 : (0 <= qcp_a1_pre)) (PreH2 : (qcp_a1_pre <= n)) (PreH3 : (qcp_a1_pre <= 256)) ,
  ((( &( "i" ) )) # UInt64  |->_)
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # UInt64  |-> qcp_a1_pre)
  **  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vle8_v_i8m8_safety_wit_2 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : (qcp_a1_pre <= i_2)) (PreH2 : (i_2 <= 256)) (PreH3 : ((i % ( 1 ) ) = 0)) (PreH4 : (i >= qcp_a1_pre)) (PreH5 : (0 <= i)) (PreH6 : (i <= qcp_a1_pre)) (PreH7 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH8 : ((0 % ( 1 ) ) = 0)) (PreH9 : (0 <= qcp_a1_pre)) (PreH10 : (qcp_a1_pre <= n)) (PreH11 : (qcp_a1_pre <= 256)) ,
  ((( &( "i" ) )) # UInt64  |-> i_2)
  **  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 256 )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # UInt64  |-> qcp_a1_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_p_vle8_v_i8m8_safety_wit_3 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : (i_2 < 256)) (PreH2 : (qcp_a1_pre <= i_2)) (PreH3 : (i_2 <= 256)) (PreH4 : ((i % ( 1 ) ) = 0)) (PreH5 : (i >= qcp_a1_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a1_pre)) (PreH8 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (0 <= qcp_a1_pre)) (PreH11 : (qcp_a1_pre <= n)) (PreH12 : (qcp_a1_pre <= 256)) ,
  ((( &( "i" ) )) # UInt64  |-> i_2)
  **  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 256 )
  **  ((( &( "qcp_r" ) )) # Ptr  |-> qcp_r_pre)
  **  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  ((( &( "qcp_a1" ) )) # UInt64  |-> qcp_a1_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vle8_v_i8m8_entail_wit_1 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (PreH1 : (0 <= qcp_a1_pre)) (PreH2 : (qcp_a1_pre <= n)) (PreH3 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.undef_full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 )
|--
  “ (0 <= 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 0 (sublist (0) (0) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 0 256 )
) \/
(
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (PreH1 : (0 <= qcp_a1_pre)) (PreH2 : (qcp_a1_pre <= n)) (PreH3 : (qcp_a1_pre <= 256)) ,
  TT && emp 
|--
  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((sublist (0) (0) (L)) = (@nil Z)) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m8_entail_wit_1_split_goal_1 := 
forall (qcp_a1_pre: Z) (n: Z) (PreH1 : (0 <= qcp_a1_pre)) (PreH2 : (qcp_a1_pre <= n)) (PreH3 : (qcp_a1_pre <= 256)) ,
  ((qcp_a1_pre % ( 1 ) ) = 0)
.

Definition qcp_p_vle8_v_i8m8_entail_wit_1_split_goal_2 := 
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (PreH1 : (0 <= qcp_a1_pre)) (PreH2 : (qcp_a1_pre <= n)) (PreH3 : (qcp_a1_pre <= 256)) ,
  ((sublist (0) (0) (L)) = (@nil Z))
.

Definition qcp_p_vle8_v_i8m8_entail_wit_2 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (0 <= n)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (i < qcp_a1_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= qcp_a1_pre)) (PreH6 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH7 : ((0 % ( 1 ) ) = 0)) (PreH8 : (0 <= qcp_a1_pre)) (PreH9 : (qcp_a1_pre <= n)) (PreH10 : (qcp_a1_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (app ((sublist (0) (i) (L))) ((cons ((Znth i L 0)) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
  **  (CharArray.full qcp_a0_pre n L )
|--
  “ (0 <= (i + 1 )) ” 
  &&  “ ((i + 1 ) <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) (sublist (0) ((i + 1 )) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i + 1 ) 256 )
) \/
(
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (0 <= n)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (i < qcp_a1_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= qcp_a1_pre)) (PreH6 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH7 : ((0 % ( 1 ) ) = 0)) (PreH8 : (0 <= qcp_a1_pre)) (PreH9 : (qcp_a1_pre <= n)) (PreH10 : (qcp_a1_pre <= 256)) ,
  TT && emp 
|--
  “ ((app ((sublist (0) (i) (L))) ((cons ((Znth i L 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (L))) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m8_entail_wit_2_split_goal_1 := 
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (0 <= n)) (PreH2 : ((i % ( 1 ) ) = 0)) (PreH3 : (i < qcp_a1_pre)) (PreH4 : (0 <= i)) (PreH5 : (i <= qcp_a1_pre)) (PreH6 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH7 : ((0 % ( 1 ) ) = 0)) (PreH8 : (0 <= qcp_a1_pre)) (PreH9 : (qcp_a1_pre <= n)) (PreH10 : (qcp_a1_pre <= 256)) ,
  ((app ((sublist (0) (i) (L))) ((cons ((Znth i L 0)) ((@nil Z))))) = (sublist (0) ((i + 1 )) (L)))
.

Definition qcp_p_vle8_v_i8m8_entail_wit_3 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (i >= qcp_a1_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a1_pre)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (0 <= qcp_a1_pre)) (PreH7 : (qcp_a1_pre <= n)) (PreH8 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ (qcp_a1_pre <= i) ” 
  &&  “ (i <= 256) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i >= qcp_a1_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
) \/
(
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (i >= qcp_a1_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a1_pre)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (0 <= qcp_a1_pre)) (PreH7 : (qcp_a1_pre <= n)) (PreH8 : (qcp_a1_pre <= 256)) ,
  TT && emp 
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ ((sublist (0) (i) (L)) = (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i - qcp_a1_pre )))))) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m8_entail_wit_3_split_goal_1 := 
forall (qcp_a1_pre: Z) (n: Z) (i: Z) (PreH1 : (i >= qcp_a1_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a1_pre)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (0 <= qcp_a1_pre)) (PreH7 : (qcp_a1_pre <= n)) (PreH8 : (qcp_a1_pre <= 256)) ,
  ((i % ( 1 ) ) = 0)
.

Definition qcp_p_vle8_v_i8m8_entail_wit_3_split_goal_2 := 
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (i >= qcp_a1_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a1_pre)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (0 <= qcp_a1_pre)) (PreH7 : (qcp_a1_pre <= n)) (PreH8 : (qcp_a1_pre <= 256)) ,
  ((sublist (0) (i) (L)) = (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i - qcp_a1_pre ))))))
.

Definition qcp_p_vle8_v_i8m8_entail_wit_4 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= i_2)) (PreH3 : (0 <= n)) (PreH4 : (i_2 < 256)) (PreH5 : (qcp_a1_pre <= i_2)) (PreH6 : (i_2 <= 256)) (PreH7 : ((i % ( 1 ) ) = 0)) (PreH8 : (i >= qcp_a1_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= qcp_a1_pre)) (PreH11 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH12 : ((0 % ( 1 ) ) = 0)) (PreH13 : (0 <= qcp_a1_pre)) (PreH14 : (qcp_a1_pre <= n)) (PreH15 : (qcp_a1_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i_2 + 1 ) (app ((app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre )))))) ((cons (0) ((@nil Z))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i_2 + 1 ) 256 )
  **  (CharArray.full qcp_a0_pre n L )
|--
  “ (qcp_a1_pre <= (i_2 + 1 )) ” 
  &&  “ ((i_2 + 1 ) <= 256) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i >= qcp_a1_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i_2 + 1 ) (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) (((i_2 + 1 ) - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") (i_2 + 1 ) 256 )
) \/
(
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= i_2)) (PreH3 : (0 <= n)) (PreH4 : (i_2 < 256)) (PreH5 : (qcp_a1_pre <= i_2)) (PreH6 : (i_2 <= 256)) (PreH7 : ((i % ( 1 ) ) = 0)) (PreH8 : (i >= qcp_a1_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= qcp_a1_pre)) (PreH11 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH12 : ((0 % ( 1 ) ) = 0)) (PreH13 : (0 <= qcp_a1_pre)) (PreH14 : (qcp_a1_pre <= n)) (PreH15 : (qcp_a1_pre <= 256)) ,
  TT && emp 
|--
  “ ((app ((app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre )))))) ((cons (0) ((@nil Z))))) = (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) (((i_2 + 1 ) - qcp_a1_pre )))))) ”
  &&  emp
).

Definition qcp_p_vle8_v_i8m8_entail_wit_4_split_goal_1 := 
forall (qcp_a1_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : ((i_2 % ( 1 ) ) = 0)) (PreH2 : (0 <= i_2)) (PreH3 : (0 <= n)) (PreH4 : (i_2 < 256)) (PreH5 : (qcp_a1_pre <= i_2)) (PreH6 : (i_2 <= 256)) (PreH7 : ((i % ( 1 ) ) = 0)) (PreH8 : (i >= qcp_a1_pre)) (PreH9 : (0 <= i)) (PreH10 : (i <= qcp_a1_pre)) (PreH11 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH12 : ((0 % ( 1 ) ) = 0)) (PreH13 : (0 <= qcp_a1_pre)) (PreH14 : (qcp_a1_pre <= n)) (PreH15 : (qcp_a1_pre <= 256)) ,
  ((app ((app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre )))))) ((cons (0) ((@nil Z))))) = (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) (((i_2 + 1 ) - qcp_a1_pre ))))))
.

Definition qcp_p_vle8_v_i8m8_return_wit_1 := 
(
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : (i_2 >= 256)) (PreH2 : (qcp_a1_pre <= i_2)) (PreH3 : (i_2 <= 256)) (PreH4 : ((i % ( 1 ) ) = 0)) (PreH5 : (i >= qcp_a1_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a1_pre)) (PreH8 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (0 <= qcp_a1_pre)) (PreH11 : (qcp_a1_pre <= n)) (PreH12 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 256 )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (256 - qcp_a1_pre )) ”
  &&  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 (app ((sublist (0) (qcp_a1_pre) (L))) (T)) )
) \/
(
forall (qcp_a1_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : (0 <= i_2)) (PreH2 : (i_2 >= 256)) (PreH3 : (qcp_a1_pre <= i_2)) (PreH4 : (i_2 <= 256)) (PreH5 : ((i % ( 1 ) ) = 0)) (PreH6 : (i >= qcp_a1_pre)) (PreH7 : (0 <= i)) (PreH8 : (i <= qcp_a1_pre)) (PreH9 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH10 : ((0 % ( 1 ) ) = 0)) (PreH11 : (0 <= qcp_a1_pre)) (PreH12 : (qcp_a1_pre <= n)) (PreH13 : (qcp_a1_pre <= 256)) ,
  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
|--
  EX (T: (@list Z)) ,
  “ ((Zlength (T)) = (256 - qcp_a1_pre )) ”
  &&  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") 256 (app ((sublist (0) (qcp_a1_pre) (L))) (T)) )
).

Definition qcp_p_vle8_v_i8m8_partial_solve_wit_1 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : (i < qcp_a1_pre)) (PreH2 : (0 <= i)) (PreH3 : (i <= qcp_a1_pre)) (PreH4 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH5 : ((0 % ( 1 ) ) = 0)) (PreH6 : (0 <= qcp_a1_pre)) (PreH7 : (qcp_a1_pre <= n)) (PreH8 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i < qcp_a1_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (((qcp_a0_pre + (i * sizeof(CHAR)))) # Char  |-> (Znth i L 0))
  **  (CharArray.missing_i qcp_a0_pre i 0 n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
.

Definition qcp_p_vle8_v_i8m8_partial_solve_wit_2 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (PreH1 : ((i % ( 1 ) ) = 0)) (PreH2 : (i < qcp_a1_pre)) (PreH3 : (0 <= i)) (PreH4 : (i <= qcp_a1_pre)) (PreH5 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH6 : ((0 % ( 1 ) ) = 0)) (PreH7 : (0 <= qcp_a1_pre)) (PreH8 : (qcp_a1_pre <= n)) (PreH9 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) (L)) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i 256 )
|--
  “ (0 <= n) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i < qcp_a1_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i i 256 )
  **  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i (sublist (0) (i) (L)) )
.

Definition qcp_p_vle8_v_i8m8_partial_solve_wit_3 := 
forall (qcp_a1_pre: Z) (qcp_a0_pre: Z) (qcp_r_pre: Z) (L: (@list Z)) (n: Z) (i: Z) (i_2: Z) (PreH1 : (i_2 < 256)) (PreH2 : (qcp_a1_pre <= i_2)) (PreH3 : (i_2 <= 256)) (PreH4 : ((i % ( 1 ) ) = 0)) (PreH5 : (i >= qcp_a1_pre)) (PreH6 : (0 <= i)) (PreH7 : (i <= qcp_a1_pre)) (PreH8 : ((qcp_a1_pre % ( 1 ) ) = 0)) (PreH9 : ((0 % ( 1 ) ) = 0)) (PreH10 : (0 <= qcp_a1_pre)) (PreH11 : (qcp_a1_pre <= n)) (PreH12 : (qcp_a1_pre <= 256)) ,
  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
  **  (CharArray.undef_seg &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 256 )
|--
  “ ((i_2 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= i_2) ” 
  &&  “ (0 <= n) ” 
  &&  “ (i_2 < 256) ” 
  &&  “ (qcp_a1_pre <= i_2) ” 
  &&  “ (i_2 <= 256) ” 
  &&  “ ((i % ( 1 ) ) = 0) ” 
  &&  “ (i >= qcp_a1_pre) ” 
  &&  “ (0 <= i) ” 
  &&  “ (i <= qcp_a1_pre) ” 
  &&  “ ((qcp_a1_pre % ( 1 ) ) = 0) ” 
  &&  “ ((0 % ( 1 ) ) = 0) ” 
  &&  “ (0 <= qcp_a1_pre) ” 
  &&  “ (qcp_a1_pre <= n) ” 
  &&  “ (qcp_a1_pre <= 256) ”
  &&  (((&((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") + (i_2 * sizeof(CHAR)))) # Char  |->_)
  **  (CharArray.undef_missing_i &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 i_2 256 )
  **  (CharArray.full qcp_a0_pre n L )
  **  (CharArray.full &((qcp_r_pre)  # "vint8m8_t" ->ₛ "s") i_2 (app ((sublist (0) (qcp_a1_pre) (L))) ((repeat_Z (0) ((i_2 - qcp_a1_pre ))))) )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_vle8_v_i8m8_safety_wit_1 : qcp_p_vle8_v_i8m8_safety_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m8_safety_wit_2 : qcp_p_vle8_v_i8m8_safety_wit_2.
Axiom proof_of_qcp_p_vle8_v_i8m8_safety_wit_3 : qcp_p_vle8_v_i8m8_safety_wit_3.
Axiom proof_of_qcp_p_vle8_v_i8m8_entail_wit_1 : qcp_p_vle8_v_i8m8_entail_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m8_entail_wit_2 : qcp_p_vle8_v_i8m8_entail_wit_2.
Axiom proof_of_qcp_p_vle8_v_i8m8_entail_wit_3 : qcp_p_vle8_v_i8m8_entail_wit_3.
Axiom proof_of_qcp_p_vle8_v_i8m8_entail_wit_4 : qcp_p_vle8_v_i8m8_entail_wit_4.
Axiom proof_of_qcp_p_vle8_v_i8m8_return_wit_1 : qcp_p_vle8_v_i8m8_return_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_1 : qcp_p_vle8_v_i8m8_partial_solve_wit_1.
Axiom proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_2 : qcp_p_vle8_v_i8m8_partial_solve_wit_2.
Axiom proof_of_qcp_p_vle8_v_i8m8_partial_solve_wit_3 : qcp_p_vle8_v_i8m8_partial_solve_wit_3.

End VC_Correct.
