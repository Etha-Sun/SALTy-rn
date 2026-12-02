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

(*----- Function vpmax_s8 -----*)

Definition vpmax_s8_safety_wit_1 := 
forall (b_pre: Z) (a_pre: Z) ,
  ((( &( "a0" ) )) # Char  |->_)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vpmax_s8_safety_wit_2 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (PreH1 : (retval = (lane8 (a_pre) (0)))) (PreH2 : ((-128) <= retval)) (PreH3 : (retval <= 127)) ,
  ((( &( "a1" ) )) # Char  |->_)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vpmax_s8_safety_wit_3 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (lane8 (a_pre) (1)))) (PreH2 : ((-128) <= retval_2)) (PreH3 : (retval_2 <= 127)) (PreH4 : (retval = (lane8 (a_pre) (0)))) (PreH5 : ((-128) <= retval)) (PreH6 : (retval <= 127)) ,
  ((( &( "a2" ) )) # Char  |->_)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition vpmax_s8_safety_wit_4 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = (lane8 (a_pre) (2)))) (PreH2 : ((-128) <= retval_3)) (PreH3 : (retval_3 <= 127)) (PreH4 : (retval_2 = (lane8 (a_pre) (1)))) (PreH5 : ((-128) <= retval_2)) (PreH6 : (retval_2 <= 127)) (PreH7 : (retval = (lane8 (a_pre) (0)))) (PreH8 : ((-128) <= retval)) (PreH9 : (retval <= 127)) ,
  ((( &( "a3" ) )) # Char  |->_)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition vpmax_s8_safety_wit_5 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 = (lane8 (a_pre) (3)))) (PreH2 : ((-128) <= retval_4)) (PreH3 : (retval_4 <= 127)) (PreH4 : (retval_3 = (lane8 (a_pre) (2)))) (PreH5 : ((-128) <= retval_3)) (PreH6 : (retval_3 <= 127)) (PreH7 : (retval_2 = (lane8 (a_pre) (1)))) (PreH8 : ((-128) <= retval_2)) (PreH9 : (retval_2 <= 127)) (PreH10 : (retval = (lane8 (a_pre) (0)))) (PreH11 : ((-128) <= retval)) (PreH12 : (retval <= 127)) ,
  ((( &( "a4" ) )) # Char  |->_)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition vpmax_s8_safety_wit_6 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_5 = (lane8 (a_pre) (4)))) (PreH2 : ((-128) <= retval_5)) (PreH3 : (retval_5 <= 127)) (PreH4 : (retval_4 = (lane8 (a_pre) (3)))) (PreH5 : ((-128) <= retval_4)) (PreH6 : (retval_4 <= 127)) (PreH7 : (retval_3 = (lane8 (a_pre) (2)))) (PreH8 : ((-128) <= retval_3)) (PreH9 : (retval_3 <= 127)) (PreH10 : (retval_2 = (lane8 (a_pre) (1)))) (PreH11 : ((-128) <= retval_2)) (PreH12 : (retval_2 <= 127)) (PreH13 : (retval = (lane8 (a_pre) (0)))) (PreH14 : ((-128) <= retval)) (PreH15 : (retval <= 127)) ,
  ((( &( "a5" ) )) # Char  |->_)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition vpmax_s8_safety_wit_7 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (PreH1 : (retval_6 = (lane8 (a_pre) (5)))) (PreH2 : ((-128) <= retval_6)) (PreH3 : (retval_6 <= 127)) (PreH4 : (retval_5 = (lane8 (a_pre) (4)))) (PreH5 : ((-128) <= retval_5)) (PreH6 : (retval_5 <= 127)) (PreH7 : (retval_4 = (lane8 (a_pre) (3)))) (PreH8 : ((-128) <= retval_4)) (PreH9 : (retval_4 <= 127)) (PreH10 : (retval_3 = (lane8 (a_pre) (2)))) (PreH11 : ((-128) <= retval_3)) (PreH12 : (retval_3 <= 127)) (PreH13 : (retval_2 = (lane8 (a_pre) (1)))) (PreH14 : ((-128) <= retval_2)) (PreH15 : (retval_2 <= 127)) (PreH16 : (retval = (lane8 (a_pre) (0)))) (PreH17 : ((-128) <= retval)) (PreH18 : (retval <= 127)) ,
  ((( &( "a6" ) )) # Char  |->_)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition vpmax_s8_safety_wit_8 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (PreH1 : (retval_7 = (lane8 (a_pre) (6)))) (PreH2 : ((-128) <= retval_7)) (PreH3 : (retval_7 <= 127)) (PreH4 : (retval_6 = (lane8 (a_pre) (5)))) (PreH5 : ((-128) <= retval_6)) (PreH6 : (retval_6 <= 127)) (PreH7 : (retval_5 = (lane8 (a_pre) (4)))) (PreH8 : ((-128) <= retval_5)) (PreH9 : (retval_5 <= 127)) (PreH10 : (retval_4 = (lane8 (a_pre) (3)))) (PreH11 : ((-128) <= retval_4)) (PreH12 : (retval_4 <= 127)) (PreH13 : (retval_3 = (lane8 (a_pre) (2)))) (PreH14 : ((-128) <= retval_3)) (PreH15 : (retval_3 <= 127)) (PreH16 : (retval_2 = (lane8 (a_pre) (1)))) (PreH17 : ((-128) <= retval_2)) (PreH18 : (retval_2 <= 127)) (PreH19 : (retval = (lane8 (a_pre) (0)))) (PreH20 : ((-128) <= retval)) (PreH21 : (retval <= 127)) ,
  ((( &( "a7" ) )) # Char  |->_)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition vpmax_s8_safety_wit_9 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (retval_8 = (lane8 (a_pre) (7)))) (PreH2 : ((-128) <= retval_8)) (PreH3 : (retval_8 <= 127)) (PreH4 : (retval_7 = (lane8 (a_pre) (6)))) (PreH5 : ((-128) <= retval_7)) (PreH6 : (retval_7 <= 127)) (PreH7 : (retval_6 = (lane8 (a_pre) (5)))) (PreH8 : ((-128) <= retval_6)) (PreH9 : (retval_6 <= 127)) (PreH10 : (retval_5 = (lane8 (a_pre) (4)))) (PreH11 : ((-128) <= retval_5)) (PreH12 : (retval_5 <= 127)) (PreH13 : (retval_4 = (lane8 (a_pre) (3)))) (PreH14 : ((-128) <= retval_4)) (PreH15 : (retval_4 <= 127)) (PreH16 : (retval_3 = (lane8 (a_pre) (2)))) (PreH17 : ((-128) <= retval_3)) (PreH18 : (retval_3 <= 127)) (PreH19 : (retval_2 = (lane8 (a_pre) (1)))) (PreH20 : ((-128) <= retval_2)) (PreH21 : (retval_2 <= 127)) (PreH22 : (retval = (lane8 (a_pre) (0)))) (PreH23 : ((-128) <= retval)) (PreH24 : (retval <= 127)) ,
  ((( &( "b0" ) )) # Char  |->_)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition vpmax_s8_safety_wit_10 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (PreH1 : (retval_9 = (lane8 (b_pre) (0)))) (PreH2 : ((-128) <= retval_9)) (PreH3 : (retval_9 <= 127)) (PreH4 : (retval_8 = (lane8 (a_pre) (7)))) (PreH5 : ((-128) <= retval_8)) (PreH6 : (retval_8 <= 127)) (PreH7 : (retval_7 = (lane8 (a_pre) (6)))) (PreH8 : ((-128) <= retval_7)) (PreH9 : (retval_7 <= 127)) (PreH10 : (retval_6 = (lane8 (a_pre) (5)))) (PreH11 : ((-128) <= retval_6)) (PreH12 : (retval_6 <= 127)) (PreH13 : (retval_5 = (lane8 (a_pre) (4)))) (PreH14 : ((-128) <= retval_5)) (PreH15 : (retval_5 <= 127)) (PreH16 : (retval_4 = (lane8 (a_pre) (3)))) (PreH17 : ((-128) <= retval_4)) (PreH18 : (retval_4 <= 127)) (PreH19 : (retval_3 = (lane8 (a_pre) (2)))) (PreH20 : ((-128) <= retval_3)) (PreH21 : (retval_3 <= 127)) (PreH22 : (retval_2 = (lane8 (a_pre) (1)))) (PreH23 : ((-128) <= retval_2)) (PreH24 : (retval_2 <= 127)) (PreH25 : (retval = (lane8 (a_pre) (0)))) (PreH26 : ((-128) <= retval)) (PreH27 : (retval <= 127)) ,
  ((( &( "b1" ) )) # Char  |->_)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (1 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 1) ”
.

Definition vpmax_s8_safety_wit_11 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (PreH1 : (retval_10 = (lane8 (b_pre) (1)))) (PreH2 : ((-128) <= retval_10)) (PreH3 : (retval_10 <= 127)) (PreH4 : (retval_9 = (lane8 (b_pre) (0)))) (PreH5 : ((-128) <= retval_9)) (PreH6 : (retval_9 <= 127)) (PreH7 : (retval_8 = (lane8 (a_pre) (7)))) (PreH8 : ((-128) <= retval_8)) (PreH9 : (retval_8 <= 127)) (PreH10 : (retval_7 = (lane8 (a_pre) (6)))) (PreH11 : ((-128) <= retval_7)) (PreH12 : (retval_7 <= 127)) (PreH13 : (retval_6 = (lane8 (a_pre) (5)))) (PreH14 : ((-128) <= retval_6)) (PreH15 : (retval_6 <= 127)) (PreH16 : (retval_5 = (lane8 (a_pre) (4)))) (PreH17 : ((-128) <= retval_5)) (PreH18 : (retval_5 <= 127)) (PreH19 : (retval_4 = (lane8 (a_pre) (3)))) (PreH20 : ((-128) <= retval_4)) (PreH21 : (retval_4 <= 127)) (PreH22 : (retval_3 = (lane8 (a_pre) (2)))) (PreH23 : ((-128) <= retval_3)) (PreH24 : (retval_3 <= 127)) (PreH25 : (retval_2 = (lane8 (a_pre) (1)))) (PreH26 : ((-128) <= retval_2)) (PreH27 : (retval_2 <= 127)) (PreH28 : (retval = (lane8 (a_pre) (0)))) (PreH29 : ((-128) <= retval)) (PreH30 : (retval <= 127)) ,
  ((( &( "b2" ) )) # Char  |->_)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (2 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 2) ”
.

Definition vpmax_s8_safety_wit_12 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (PreH1 : (retval_11 = (lane8 (b_pre) (2)))) (PreH2 : ((-128) <= retval_11)) (PreH3 : (retval_11 <= 127)) (PreH4 : (retval_10 = (lane8 (b_pre) (1)))) (PreH5 : ((-128) <= retval_10)) (PreH6 : (retval_10 <= 127)) (PreH7 : (retval_9 = (lane8 (b_pre) (0)))) (PreH8 : ((-128) <= retval_9)) (PreH9 : (retval_9 <= 127)) (PreH10 : (retval_8 = (lane8 (a_pre) (7)))) (PreH11 : ((-128) <= retval_8)) (PreH12 : (retval_8 <= 127)) (PreH13 : (retval_7 = (lane8 (a_pre) (6)))) (PreH14 : ((-128) <= retval_7)) (PreH15 : (retval_7 <= 127)) (PreH16 : (retval_6 = (lane8 (a_pre) (5)))) (PreH17 : ((-128) <= retval_6)) (PreH18 : (retval_6 <= 127)) (PreH19 : (retval_5 = (lane8 (a_pre) (4)))) (PreH20 : ((-128) <= retval_5)) (PreH21 : (retval_5 <= 127)) (PreH22 : (retval_4 = (lane8 (a_pre) (3)))) (PreH23 : ((-128) <= retval_4)) (PreH24 : (retval_4 <= 127)) (PreH25 : (retval_3 = (lane8 (a_pre) (2)))) (PreH26 : ((-128) <= retval_3)) (PreH27 : (retval_3 <= 127)) (PreH28 : (retval_2 = (lane8 (a_pre) (1)))) (PreH29 : ((-128) <= retval_2)) (PreH30 : (retval_2 <= 127)) (PreH31 : (retval = (lane8 (a_pre) (0)))) (PreH32 : ((-128) <= retval)) (PreH33 : (retval <= 127)) ,
  ((( &( "b3" ) )) # Char  |->_)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (3 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 3) ”
.

Definition vpmax_s8_safety_wit_13 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (PreH1 : (retval_12 = (lane8 (b_pre) (3)))) (PreH2 : ((-128) <= retval_12)) (PreH3 : (retval_12 <= 127)) (PreH4 : (retval_11 = (lane8 (b_pre) (2)))) (PreH5 : ((-128) <= retval_11)) (PreH6 : (retval_11 <= 127)) (PreH7 : (retval_10 = (lane8 (b_pre) (1)))) (PreH8 : ((-128) <= retval_10)) (PreH9 : (retval_10 <= 127)) (PreH10 : (retval_9 = (lane8 (b_pre) (0)))) (PreH11 : ((-128) <= retval_9)) (PreH12 : (retval_9 <= 127)) (PreH13 : (retval_8 = (lane8 (a_pre) (7)))) (PreH14 : ((-128) <= retval_8)) (PreH15 : (retval_8 <= 127)) (PreH16 : (retval_7 = (lane8 (a_pre) (6)))) (PreH17 : ((-128) <= retval_7)) (PreH18 : (retval_7 <= 127)) (PreH19 : (retval_6 = (lane8 (a_pre) (5)))) (PreH20 : ((-128) <= retval_6)) (PreH21 : (retval_6 <= 127)) (PreH22 : (retval_5 = (lane8 (a_pre) (4)))) (PreH23 : ((-128) <= retval_5)) (PreH24 : (retval_5 <= 127)) (PreH25 : (retval_4 = (lane8 (a_pre) (3)))) (PreH26 : ((-128) <= retval_4)) (PreH27 : (retval_4 <= 127)) (PreH28 : (retval_3 = (lane8 (a_pre) (2)))) (PreH29 : ((-128) <= retval_3)) (PreH30 : (retval_3 <= 127)) (PreH31 : (retval_2 = (lane8 (a_pre) (1)))) (PreH32 : ((-128) <= retval_2)) (PreH33 : (retval_2 <= 127)) (PreH34 : (retval = (lane8 (a_pre) (0)))) (PreH35 : ((-128) <= retval)) (PreH36 : (retval <= 127)) ,
  ((( &( "b4" ) )) # Char  |->_)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (4 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 4) ”
.

Definition vpmax_s8_safety_wit_14 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (PreH1 : (retval_13 = (lane8 (b_pre) (4)))) (PreH2 : ((-128) <= retval_13)) (PreH3 : (retval_13 <= 127)) (PreH4 : (retval_12 = (lane8 (b_pre) (3)))) (PreH5 : ((-128) <= retval_12)) (PreH6 : (retval_12 <= 127)) (PreH7 : (retval_11 = (lane8 (b_pre) (2)))) (PreH8 : ((-128) <= retval_11)) (PreH9 : (retval_11 <= 127)) (PreH10 : (retval_10 = (lane8 (b_pre) (1)))) (PreH11 : ((-128) <= retval_10)) (PreH12 : (retval_10 <= 127)) (PreH13 : (retval_9 = (lane8 (b_pre) (0)))) (PreH14 : ((-128) <= retval_9)) (PreH15 : (retval_9 <= 127)) (PreH16 : (retval_8 = (lane8 (a_pre) (7)))) (PreH17 : ((-128) <= retval_8)) (PreH18 : (retval_8 <= 127)) (PreH19 : (retval_7 = (lane8 (a_pre) (6)))) (PreH20 : ((-128) <= retval_7)) (PreH21 : (retval_7 <= 127)) (PreH22 : (retval_6 = (lane8 (a_pre) (5)))) (PreH23 : ((-128) <= retval_6)) (PreH24 : (retval_6 <= 127)) (PreH25 : (retval_5 = (lane8 (a_pre) (4)))) (PreH26 : ((-128) <= retval_5)) (PreH27 : (retval_5 <= 127)) (PreH28 : (retval_4 = (lane8 (a_pre) (3)))) (PreH29 : ((-128) <= retval_4)) (PreH30 : (retval_4 <= 127)) (PreH31 : (retval_3 = (lane8 (a_pre) (2)))) (PreH32 : ((-128) <= retval_3)) (PreH33 : (retval_3 <= 127)) (PreH34 : (retval_2 = (lane8 (a_pre) (1)))) (PreH35 : ((-128) <= retval_2)) (PreH36 : (retval_2 <= 127)) (PreH37 : (retval = (lane8 (a_pre) (0)))) (PreH38 : ((-128) <= retval)) (PreH39 : (retval <= 127)) ,
  ((( &( "b5" ) )) # Char  |->_)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (5 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 5) ”
.

Definition vpmax_s8_safety_wit_15 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (PreH1 : (retval_14 = (lane8 (b_pre) (5)))) (PreH2 : ((-128) <= retval_14)) (PreH3 : (retval_14 <= 127)) (PreH4 : (retval_13 = (lane8 (b_pre) (4)))) (PreH5 : ((-128) <= retval_13)) (PreH6 : (retval_13 <= 127)) (PreH7 : (retval_12 = (lane8 (b_pre) (3)))) (PreH8 : ((-128) <= retval_12)) (PreH9 : (retval_12 <= 127)) (PreH10 : (retval_11 = (lane8 (b_pre) (2)))) (PreH11 : ((-128) <= retval_11)) (PreH12 : (retval_11 <= 127)) (PreH13 : (retval_10 = (lane8 (b_pre) (1)))) (PreH14 : ((-128) <= retval_10)) (PreH15 : (retval_10 <= 127)) (PreH16 : (retval_9 = (lane8 (b_pre) (0)))) (PreH17 : ((-128) <= retval_9)) (PreH18 : (retval_9 <= 127)) (PreH19 : (retval_8 = (lane8 (a_pre) (7)))) (PreH20 : ((-128) <= retval_8)) (PreH21 : (retval_8 <= 127)) (PreH22 : (retval_7 = (lane8 (a_pre) (6)))) (PreH23 : ((-128) <= retval_7)) (PreH24 : (retval_7 <= 127)) (PreH25 : (retval_6 = (lane8 (a_pre) (5)))) (PreH26 : ((-128) <= retval_6)) (PreH27 : (retval_6 <= 127)) (PreH28 : (retval_5 = (lane8 (a_pre) (4)))) (PreH29 : ((-128) <= retval_5)) (PreH30 : (retval_5 <= 127)) (PreH31 : (retval_4 = (lane8 (a_pre) (3)))) (PreH32 : ((-128) <= retval_4)) (PreH33 : (retval_4 <= 127)) (PreH34 : (retval_3 = (lane8 (a_pre) (2)))) (PreH35 : ((-128) <= retval_3)) (PreH36 : (retval_3 <= 127)) (PreH37 : (retval_2 = (lane8 (a_pre) (1)))) (PreH38 : ((-128) <= retval_2)) (PreH39 : (retval_2 <= 127)) (PreH40 : (retval = (lane8 (a_pre) (0)))) (PreH41 : ((-128) <= retval)) (PreH42 : (retval <= 127)) ,
  ((( &( "b6" ) )) # Char  |->_)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (6 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 6) ”
.

Definition vpmax_s8_safety_wit_16 := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (PreH1 : (retval_15 = (lane8 (b_pre) (6)))) (PreH2 : ((-128) <= retval_15)) (PreH3 : (retval_15 <= 127)) (PreH4 : (retval_14 = (lane8 (b_pre) (5)))) (PreH5 : ((-128) <= retval_14)) (PreH6 : (retval_14 <= 127)) (PreH7 : (retval_13 = (lane8 (b_pre) (4)))) (PreH8 : ((-128) <= retval_13)) (PreH9 : (retval_13 <= 127)) (PreH10 : (retval_12 = (lane8 (b_pre) (3)))) (PreH11 : ((-128) <= retval_12)) (PreH12 : (retval_12 <= 127)) (PreH13 : (retval_11 = (lane8 (b_pre) (2)))) (PreH14 : ((-128) <= retval_11)) (PreH15 : (retval_11 <= 127)) (PreH16 : (retval_10 = (lane8 (b_pre) (1)))) (PreH17 : ((-128) <= retval_10)) (PreH18 : (retval_10 <= 127)) (PreH19 : (retval_9 = (lane8 (b_pre) (0)))) (PreH20 : ((-128) <= retval_9)) (PreH21 : (retval_9 <= 127)) (PreH22 : (retval_8 = (lane8 (a_pre) (7)))) (PreH23 : ((-128) <= retval_8)) (PreH24 : (retval_8 <= 127)) (PreH25 : (retval_7 = (lane8 (a_pre) (6)))) (PreH26 : ((-128) <= retval_7)) (PreH27 : (retval_7 <= 127)) (PreH28 : (retval_6 = (lane8 (a_pre) (5)))) (PreH29 : ((-128) <= retval_6)) (PreH30 : (retval_6 <= 127)) (PreH31 : (retval_5 = (lane8 (a_pre) (4)))) (PreH32 : ((-128) <= retval_5)) (PreH33 : (retval_5 <= 127)) (PreH34 : (retval_4 = (lane8 (a_pre) (3)))) (PreH35 : ((-128) <= retval_4)) (PreH36 : (retval_4 <= 127)) (PreH37 : (retval_3 = (lane8 (a_pre) (2)))) (PreH38 : ((-128) <= retval_3)) (PreH39 : (retval_3 <= 127)) (PreH40 : (retval_2 = (lane8 (a_pre) (1)))) (PreH41 : ((-128) <= retval_2)) (PreH42 : (retval_2 <= 127)) (PreH43 : (retval = (lane8 (a_pre) (0)))) (PreH44 : ((-128) <= retval)) (PreH45 : (retval <= 127)) ,
  ((( &( "b7" ) )) # Char  |->_)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (7 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 7) ”
.

Definition vpmax_s8_return_wit_1 := 
(
forall (b_pre: Z) (a_pre: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval_25: Z) (retval: Z) (PreH1 : (retval = (pack8 (retval_18) (retval_19) (retval_20) (retval_21) (retval_22) (retval_23) (retval_24) (retval_25)))) (PreH2 : (retval_25 = (zmax (retval_16) (retval_17)))) (PreH3 : (retval_24 = (zmax (retval_14) (retval_15)))) (PreH4 : (retval_23 = (zmax (retval_12) (retval_13)))) (PreH5 : (retval_22 = (zmax (retval_10) (retval_11)))) (PreH6 : (retval_21 = (zmax (retval_8) (retval_9)))) (PreH7 : (retval_20 = (zmax (retval_6) (retval_7)))) (PreH8 : (retval_19 = (zmax (retval_4) (retval_5)))) (PreH9 : (retval_18 = (zmax (retval_2) (retval_3)))) (PreH10 : (retval_17 = (lane8 (b_pre) (7)))) (PreH11 : ((-128) <= retval_17)) (PreH12 : (retval_17 <= 127)) (PreH13 : (retval_16 = (lane8 (b_pre) (6)))) (PreH14 : ((-128) <= retval_16)) (PreH15 : (retval_16 <= 127)) (PreH16 : (retval_15 = (lane8 (b_pre) (5)))) (PreH17 : ((-128) <= retval_15)) (PreH18 : (retval_15 <= 127)) (PreH19 : (retval_14 = (lane8 (b_pre) (4)))) (PreH20 : ((-128) <= retval_14)) (PreH21 : (retval_14 <= 127)) (PreH22 : (retval_13 = (lane8 (b_pre) (3)))) (PreH23 : ((-128) <= retval_13)) (PreH24 : (retval_13 <= 127)) (PreH25 : (retval_12 = (lane8 (b_pre) (2)))) (PreH26 : ((-128) <= retval_12)) (PreH27 : (retval_12 <= 127)) (PreH28 : (retval_11 = (lane8 (b_pre) (1)))) (PreH29 : ((-128) <= retval_11)) (PreH30 : (retval_11 <= 127)) (PreH31 : (retval_10 = (lane8 (b_pre) (0)))) (PreH32 : ((-128) <= retval_10)) (PreH33 : (retval_10 <= 127)) (PreH34 : (retval_9 = (lane8 (a_pre) (7)))) (PreH35 : ((-128) <= retval_9)) (PreH36 : (retval_9 <= 127)) (PreH37 : (retval_8 = (lane8 (a_pre) (6)))) (PreH38 : ((-128) <= retval_8)) (PreH39 : (retval_8 <= 127)) (PreH40 : (retval_7 = (lane8 (a_pre) (5)))) (PreH41 : ((-128) <= retval_7)) (PreH42 : (retval_7 <= 127)) (PreH43 : (retval_6 = (lane8 (a_pre) (4)))) (PreH44 : ((-128) <= retval_6)) (PreH45 : (retval_6 <= 127)) (PreH46 : (retval_5 = (lane8 (a_pre) (3)))) (PreH47 : ((-128) <= retval_5)) (PreH48 : (retval_5 <= 127)) (PreH49 : (retval_4 = (lane8 (a_pre) (2)))) (PreH50 : ((-128) <= retval_4)) (PreH51 : (retval_4 <= 127)) (PreH52 : (retval_3 = (lane8 (a_pre) (1)))) (PreH53 : ((-128) <= retval_3)) (PreH54 : (retval_3 <= 127)) (PreH55 : (retval_2 = (lane8 (a_pre) (0)))) (PreH56 : ((-128) <= retval_2)) (PreH57 : (retval_2 <= 127)) ,
  TT && emp 
|--
  “ (retval = (pack8 ((zmax ((lane8 (a_pre) (0))) ((lane8 (a_pre) (1))))) ((zmax ((lane8 (a_pre) (2))) ((lane8 (a_pre) (3))))) ((zmax ((lane8 (a_pre) (4))) ((lane8 (a_pre) (5))))) ((zmax ((lane8 (a_pre) (6))) ((lane8 (a_pre) (7))))) ((zmax ((lane8 (b_pre) (0))) ((lane8 (b_pre) (1))))) ((zmax ((lane8 (b_pre) (2))) ((lane8 (b_pre) (3))))) ((zmax ((lane8 (b_pre) (4))) ((lane8 (b_pre) (5))))) ((zmax ((lane8 (b_pre) (6))) ((lane8 (b_pre) (7))))))) ”
  &&  emp
) \/
(
forall (b_pre: Z) (a_pre: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval_25: Z) (retval: Z) (PreH1 : (retval = (pack8 (retval_18) (retval_19) (retval_20) (retval_21) (retval_22) (retval_23) (retval_24) (retval_25)))) (PreH2 : (retval_25 = (zmax (retval_16) (retval_17)))) (PreH3 : (retval_24 = (zmax (retval_14) (retval_15)))) (PreH4 : (retval_23 = (zmax (retval_12) (retval_13)))) (PreH5 : (retval_22 = (zmax (retval_10) (retval_11)))) (PreH6 : (retval_21 = (zmax (retval_8) (retval_9)))) (PreH7 : (retval_20 = (zmax (retval_6) (retval_7)))) (PreH8 : (retval_19 = (zmax (retval_4) (retval_5)))) (PreH9 : (retval_18 = (zmax (retval_2) (retval_3)))) (PreH10 : (retval_17 = (lane8 (b_pre) (7)))) (PreH11 : ((-128) <= retval_17)) (PreH12 : (retval_17 <= 127)) (PreH13 : (retval_16 = (lane8 (b_pre) (6)))) (PreH14 : ((-128) <= retval_16)) (PreH15 : (retval_16 <= 127)) (PreH16 : (retval_15 = (lane8 (b_pre) (5)))) (PreH17 : ((-128) <= retval_15)) (PreH18 : (retval_15 <= 127)) (PreH19 : (retval_14 = (lane8 (b_pre) (4)))) (PreH20 : ((-128) <= retval_14)) (PreH21 : (retval_14 <= 127)) (PreH22 : (retval_13 = (lane8 (b_pre) (3)))) (PreH23 : ((-128) <= retval_13)) (PreH24 : (retval_13 <= 127)) (PreH25 : (retval_12 = (lane8 (b_pre) (2)))) (PreH26 : ((-128) <= retval_12)) (PreH27 : (retval_12 <= 127)) (PreH28 : (retval_11 = (lane8 (b_pre) (1)))) (PreH29 : ((-128) <= retval_11)) (PreH30 : (retval_11 <= 127)) (PreH31 : (retval_10 = (lane8 (b_pre) (0)))) (PreH32 : ((-128) <= retval_10)) (PreH33 : (retval_10 <= 127)) (PreH34 : (retval_9 = (lane8 (a_pre) (7)))) (PreH35 : ((-128) <= retval_9)) (PreH36 : (retval_9 <= 127)) (PreH37 : (retval_8 = (lane8 (a_pre) (6)))) (PreH38 : ((-128) <= retval_8)) (PreH39 : (retval_8 <= 127)) (PreH40 : (retval_7 = (lane8 (a_pre) (5)))) (PreH41 : ((-128) <= retval_7)) (PreH42 : (retval_7 <= 127)) (PreH43 : (retval_6 = (lane8 (a_pre) (4)))) (PreH44 : ((-128) <= retval_6)) (PreH45 : (retval_6 <= 127)) (PreH46 : (retval_5 = (lane8 (a_pre) (3)))) (PreH47 : ((-128) <= retval_5)) (PreH48 : (retval_5 <= 127)) (PreH49 : (retval_4 = (lane8 (a_pre) (2)))) (PreH50 : ((-128) <= retval_4)) (PreH51 : (retval_4 <= 127)) (PreH52 : (retval_3 = (lane8 (a_pre) (1)))) (PreH53 : ((-128) <= retval_3)) (PreH54 : (retval_3 <= 127)) (PreH55 : (retval_2 = (lane8 (a_pre) (0)))) (PreH56 : ((-128) <= retval_2)) (PreH57 : (retval_2 <= 127)) ,
  TT && emp 
|--
  “ (retval = (pack8 ((zmax (retval_2) (retval_3))) ((zmax (retval_4) (retval_5))) ((zmax (retval_6) (retval_7))) ((zmax (retval_8) (retval_9))) ((zmax (retval_10) (retval_11))) ((zmax (retval_12) (retval_13))) ((zmax (retval_14) (retval_15))) ((zmax (retval_16) (retval_17))))) ”
  &&  emp
).

Definition vpmax_s8_return_wit_1_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval_25: Z) (retval: Z) (PreH1 : (retval = (pack8 (retval_18) (retval_19) (retval_20) (retval_21) (retval_22) (retval_23) (retval_24) (retval_25)))) (PreH2 : (retval_25 = (zmax (retval_16) (retval_17)))) (PreH3 : (retval_24 = (zmax (retval_14) (retval_15)))) (PreH4 : (retval_23 = (zmax (retval_12) (retval_13)))) (PreH5 : (retval_22 = (zmax (retval_10) (retval_11)))) (PreH6 : (retval_21 = (zmax (retval_8) (retval_9)))) (PreH7 : (retval_20 = (zmax (retval_6) (retval_7)))) (PreH8 : (retval_19 = (zmax (retval_4) (retval_5)))) (PreH9 : (retval_18 = (zmax (retval_2) (retval_3)))) (PreH10 : (retval_17 = (lane8 (b_pre) (7)))) (PreH11 : ((-128) <= retval_17)) (PreH12 : (retval_17 <= 127)) (PreH13 : (retval_16 = (lane8 (b_pre) (6)))) (PreH14 : ((-128) <= retval_16)) (PreH15 : (retval_16 <= 127)) (PreH16 : (retval_15 = (lane8 (b_pre) (5)))) (PreH17 : ((-128) <= retval_15)) (PreH18 : (retval_15 <= 127)) (PreH19 : (retval_14 = (lane8 (b_pre) (4)))) (PreH20 : ((-128) <= retval_14)) (PreH21 : (retval_14 <= 127)) (PreH22 : (retval_13 = (lane8 (b_pre) (3)))) (PreH23 : ((-128) <= retval_13)) (PreH24 : (retval_13 <= 127)) (PreH25 : (retval_12 = (lane8 (b_pre) (2)))) (PreH26 : ((-128) <= retval_12)) (PreH27 : (retval_12 <= 127)) (PreH28 : (retval_11 = (lane8 (b_pre) (1)))) (PreH29 : ((-128) <= retval_11)) (PreH30 : (retval_11 <= 127)) (PreH31 : (retval_10 = (lane8 (b_pre) (0)))) (PreH32 : ((-128) <= retval_10)) (PreH33 : (retval_10 <= 127)) (PreH34 : (retval_9 = (lane8 (a_pre) (7)))) (PreH35 : ((-128) <= retval_9)) (PreH36 : (retval_9 <= 127)) (PreH37 : (retval_8 = (lane8 (a_pre) (6)))) (PreH38 : ((-128) <= retval_8)) (PreH39 : (retval_8 <= 127)) (PreH40 : (retval_7 = (lane8 (a_pre) (5)))) (PreH41 : ((-128) <= retval_7)) (PreH42 : (retval_7 <= 127)) (PreH43 : (retval_6 = (lane8 (a_pre) (4)))) (PreH44 : ((-128) <= retval_6)) (PreH45 : (retval_6 <= 127)) (PreH46 : (retval_5 = (lane8 (a_pre) (3)))) (PreH47 : ((-128) <= retval_5)) (PreH48 : (retval_5 <= 127)) (PreH49 : (retval_4 = (lane8 (a_pre) (2)))) (PreH50 : ((-128) <= retval_4)) (PreH51 : (retval_4 <= 127)) (PreH52 : (retval_3 = (lane8 (a_pre) (1)))) (PreH53 : ((-128) <= retval_3)) (PreH54 : (retval_3 <= 127)) (PreH55 : (retval_2 = (lane8 (a_pre) (0)))) (PreH56 : ((-128) <= retval_2)) (PreH57 : (retval_2 <= 127)) ,
  (retval = (pack8 ((zmax (retval_2) (retval_3))) ((zmax (retval_4) (retval_5))) ((zmax (retval_6) (retval_7))) ((zmax (retval_8) (retval_9))) ((zmax (retval_10) (retval_11))) ((zmax (retval_12) (retval_13))) ((zmax (retval_14) (retval_15))) ((zmax (retval_16) (retval_17)))))
.

Definition vpmax_s8_partial_solve_wit_1_pure := 
forall (b_pre: Z) (a_pre: Z) ,
  ((( &( "a0" ) )) # Char  |->_)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_1_aux := 
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_1 := vpmax_s8_partial_solve_wit_1_pure -> vpmax_s8_partial_solve_wit_1_aux.

Definition vpmax_s8_partial_solve_wit_2_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (PreH1 : (retval = (lane8 (a_pre) (0)))) (PreH2 : ((-128) <= retval)) (PreH3 : (retval <= 127)) ,
  ((( &( "a1" ) )) # Char  |->_)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 1) ” 
  &&  “ (1 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_2_aux := 
forall (a_pre: Z) (retval: Z) (PreH1 : (retval = (lane8 (a_pre) (0)))) (PreH2 : ((-128) <= retval)) (PreH3 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 1) ” 
  &&  “ (1 < 8) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_2 := vpmax_s8_partial_solve_wit_2_pure -> vpmax_s8_partial_solve_wit_2_aux.

Definition vpmax_s8_partial_solve_wit_3_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (lane8 (a_pre) (1)))) (PreH2 : ((-128) <= retval_2)) (PreH3 : (retval_2 <= 127)) (PreH4 : (retval = (lane8 (a_pre) (0)))) (PreH5 : ((-128) <= retval)) (PreH6 : (retval <= 127)) ,
  ((( &( "a2" ) )) # Char  |->_)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 2) ” 
  &&  “ (2 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_3_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (PreH1 : (retval_2 = (lane8 (a_pre) (1)))) (PreH2 : ((-128) <= retval_2)) (PreH3 : (retval_2 <= 127)) (PreH4 : (retval = (lane8 (a_pre) (0)))) (PreH5 : ((-128) <= retval)) (PreH6 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 2) ” 
  &&  “ (2 < 8) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_3 := vpmax_s8_partial_solve_wit_3_pure -> vpmax_s8_partial_solve_wit_3_aux.

Definition vpmax_s8_partial_solve_wit_4_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = (lane8 (a_pre) (2)))) (PreH2 : ((-128) <= retval_3)) (PreH3 : (retval_3 <= 127)) (PreH4 : (retval_2 = (lane8 (a_pre) (1)))) (PreH5 : ((-128) <= retval_2)) (PreH6 : (retval_2 <= 127)) (PreH7 : (retval = (lane8 (a_pre) (0)))) (PreH8 : ((-128) <= retval)) (PreH9 : (retval <= 127)) ,
  ((( &( "a3" ) )) # Char  |->_)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 3) ” 
  &&  “ (3 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_4_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (PreH1 : (retval_3 = (lane8 (a_pre) (2)))) (PreH2 : ((-128) <= retval_3)) (PreH3 : (retval_3 <= 127)) (PreH4 : (retval_2 = (lane8 (a_pre) (1)))) (PreH5 : ((-128) <= retval_2)) (PreH6 : (retval_2 <= 127)) (PreH7 : (retval = (lane8 (a_pre) (0)))) (PreH8 : ((-128) <= retval)) (PreH9 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 3) ” 
  &&  “ (3 < 8) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_4 := vpmax_s8_partial_solve_wit_4_pure -> vpmax_s8_partial_solve_wit_4_aux.

Definition vpmax_s8_partial_solve_wit_5_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 = (lane8 (a_pre) (3)))) (PreH2 : ((-128) <= retval_4)) (PreH3 : (retval_4 <= 127)) (PreH4 : (retval_3 = (lane8 (a_pre) (2)))) (PreH5 : ((-128) <= retval_3)) (PreH6 : (retval_3 <= 127)) (PreH7 : (retval_2 = (lane8 (a_pre) (1)))) (PreH8 : ((-128) <= retval_2)) (PreH9 : (retval_2 <= 127)) (PreH10 : (retval = (lane8 (a_pre) (0)))) (PreH11 : ((-128) <= retval)) (PreH12 : (retval <= 127)) ,
  ((( &( "a4" ) )) # Char  |->_)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 4) ” 
  &&  “ (4 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_5_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (PreH1 : (retval_4 = (lane8 (a_pre) (3)))) (PreH2 : ((-128) <= retval_4)) (PreH3 : (retval_4 <= 127)) (PreH4 : (retval_3 = (lane8 (a_pre) (2)))) (PreH5 : ((-128) <= retval_3)) (PreH6 : (retval_3 <= 127)) (PreH7 : (retval_2 = (lane8 (a_pre) (1)))) (PreH8 : ((-128) <= retval_2)) (PreH9 : (retval_2 <= 127)) (PreH10 : (retval = (lane8 (a_pre) (0)))) (PreH11 : ((-128) <= retval)) (PreH12 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 4) ” 
  &&  “ (4 < 8) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_5 := vpmax_s8_partial_solve_wit_5_pure -> vpmax_s8_partial_solve_wit_5_aux.

Definition vpmax_s8_partial_solve_wit_6_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_5 = (lane8 (a_pre) (4)))) (PreH2 : ((-128) <= retval_5)) (PreH3 : (retval_5 <= 127)) (PreH4 : (retval_4 = (lane8 (a_pre) (3)))) (PreH5 : ((-128) <= retval_4)) (PreH6 : (retval_4 <= 127)) (PreH7 : (retval_3 = (lane8 (a_pre) (2)))) (PreH8 : ((-128) <= retval_3)) (PreH9 : (retval_3 <= 127)) (PreH10 : (retval_2 = (lane8 (a_pre) (1)))) (PreH11 : ((-128) <= retval_2)) (PreH12 : (retval_2 <= 127)) (PreH13 : (retval = (lane8 (a_pre) (0)))) (PreH14 : ((-128) <= retval)) (PreH15 : (retval <= 127)) ,
  ((( &( "a5" ) )) # Char  |->_)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 5) ” 
  &&  “ (5 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_6_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (PreH1 : (retval_5 = (lane8 (a_pre) (4)))) (PreH2 : ((-128) <= retval_5)) (PreH3 : (retval_5 <= 127)) (PreH4 : (retval_4 = (lane8 (a_pre) (3)))) (PreH5 : ((-128) <= retval_4)) (PreH6 : (retval_4 <= 127)) (PreH7 : (retval_3 = (lane8 (a_pre) (2)))) (PreH8 : ((-128) <= retval_3)) (PreH9 : (retval_3 <= 127)) (PreH10 : (retval_2 = (lane8 (a_pre) (1)))) (PreH11 : ((-128) <= retval_2)) (PreH12 : (retval_2 <= 127)) (PreH13 : (retval = (lane8 (a_pre) (0)))) (PreH14 : ((-128) <= retval)) (PreH15 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 5) ” 
  &&  “ (5 < 8) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_6 := vpmax_s8_partial_solve_wit_6_pure -> vpmax_s8_partial_solve_wit_6_aux.

Definition vpmax_s8_partial_solve_wit_7_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (PreH1 : (retval_6 = (lane8 (a_pre) (5)))) (PreH2 : ((-128) <= retval_6)) (PreH3 : (retval_6 <= 127)) (PreH4 : (retval_5 = (lane8 (a_pre) (4)))) (PreH5 : ((-128) <= retval_5)) (PreH6 : (retval_5 <= 127)) (PreH7 : (retval_4 = (lane8 (a_pre) (3)))) (PreH8 : ((-128) <= retval_4)) (PreH9 : (retval_4 <= 127)) (PreH10 : (retval_3 = (lane8 (a_pre) (2)))) (PreH11 : ((-128) <= retval_3)) (PreH12 : (retval_3 <= 127)) (PreH13 : (retval_2 = (lane8 (a_pre) (1)))) (PreH14 : ((-128) <= retval_2)) (PreH15 : (retval_2 <= 127)) (PreH16 : (retval = (lane8 (a_pre) (0)))) (PreH17 : ((-128) <= retval)) (PreH18 : (retval <= 127)) ,
  ((( &( "a6" ) )) # Char  |->_)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 6) ” 
  &&  “ (6 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_7_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (PreH1 : (retval_6 = (lane8 (a_pre) (5)))) (PreH2 : ((-128) <= retval_6)) (PreH3 : (retval_6 <= 127)) (PreH4 : (retval_5 = (lane8 (a_pre) (4)))) (PreH5 : ((-128) <= retval_5)) (PreH6 : (retval_5 <= 127)) (PreH7 : (retval_4 = (lane8 (a_pre) (3)))) (PreH8 : ((-128) <= retval_4)) (PreH9 : (retval_4 <= 127)) (PreH10 : (retval_3 = (lane8 (a_pre) (2)))) (PreH11 : ((-128) <= retval_3)) (PreH12 : (retval_3 <= 127)) (PreH13 : (retval_2 = (lane8 (a_pre) (1)))) (PreH14 : ((-128) <= retval_2)) (PreH15 : (retval_2 <= 127)) (PreH16 : (retval = (lane8 (a_pre) (0)))) (PreH17 : ((-128) <= retval)) (PreH18 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 6) ” 
  &&  “ (6 < 8) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_7 := vpmax_s8_partial_solve_wit_7_pure -> vpmax_s8_partial_solve_wit_7_aux.

Definition vpmax_s8_partial_solve_wit_8_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (PreH1 : (retval_7 = (lane8 (a_pre) (6)))) (PreH2 : ((-128) <= retval_7)) (PreH3 : (retval_7 <= 127)) (PreH4 : (retval_6 = (lane8 (a_pre) (5)))) (PreH5 : ((-128) <= retval_6)) (PreH6 : (retval_6 <= 127)) (PreH7 : (retval_5 = (lane8 (a_pre) (4)))) (PreH8 : ((-128) <= retval_5)) (PreH9 : (retval_5 <= 127)) (PreH10 : (retval_4 = (lane8 (a_pre) (3)))) (PreH11 : ((-128) <= retval_4)) (PreH12 : (retval_4 <= 127)) (PreH13 : (retval_3 = (lane8 (a_pre) (2)))) (PreH14 : ((-128) <= retval_3)) (PreH15 : (retval_3 <= 127)) (PreH16 : (retval_2 = (lane8 (a_pre) (1)))) (PreH17 : ((-128) <= retval_2)) (PreH18 : (retval_2 <= 127)) (PreH19 : (retval = (lane8 (a_pre) (0)))) (PreH20 : ((-128) <= retval)) (PreH21 : (retval <= 127)) ,
  ((( &( "a7" ) )) # Char  |->_)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 7) ” 
  &&  “ (7 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_8_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (PreH1 : (retval_7 = (lane8 (a_pre) (6)))) (PreH2 : ((-128) <= retval_7)) (PreH3 : (retval_7 <= 127)) (PreH4 : (retval_6 = (lane8 (a_pre) (5)))) (PreH5 : ((-128) <= retval_6)) (PreH6 : (retval_6 <= 127)) (PreH7 : (retval_5 = (lane8 (a_pre) (4)))) (PreH8 : ((-128) <= retval_5)) (PreH9 : (retval_5 <= 127)) (PreH10 : (retval_4 = (lane8 (a_pre) (3)))) (PreH11 : ((-128) <= retval_4)) (PreH12 : (retval_4 <= 127)) (PreH13 : (retval_3 = (lane8 (a_pre) (2)))) (PreH14 : ((-128) <= retval_3)) (PreH15 : (retval_3 <= 127)) (PreH16 : (retval_2 = (lane8 (a_pre) (1)))) (PreH17 : ((-128) <= retval_2)) (PreH18 : (retval_2 <= 127)) (PreH19 : (retval = (lane8 (a_pre) (0)))) (PreH20 : ((-128) <= retval)) (PreH21 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 7) ” 
  &&  “ (7 < 8) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_8 := vpmax_s8_partial_solve_wit_8_pure -> vpmax_s8_partial_solve_wit_8_aux.

Definition vpmax_s8_partial_solve_wit_9_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (retval_8 = (lane8 (a_pre) (7)))) (PreH2 : ((-128) <= retval_8)) (PreH3 : (retval_8 <= 127)) (PreH4 : (retval_7 = (lane8 (a_pre) (6)))) (PreH5 : ((-128) <= retval_7)) (PreH6 : (retval_7 <= 127)) (PreH7 : (retval_6 = (lane8 (a_pre) (5)))) (PreH8 : ((-128) <= retval_6)) (PreH9 : (retval_6 <= 127)) (PreH10 : (retval_5 = (lane8 (a_pre) (4)))) (PreH11 : ((-128) <= retval_5)) (PreH12 : (retval_5 <= 127)) (PreH13 : (retval_4 = (lane8 (a_pre) (3)))) (PreH14 : ((-128) <= retval_4)) (PreH15 : (retval_4 <= 127)) (PreH16 : (retval_3 = (lane8 (a_pre) (2)))) (PreH17 : ((-128) <= retval_3)) (PreH18 : (retval_3 <= 127)) (PreH19 : (retval_2 = (lane8 (a_pre) (1)))) (PreH20 : ((-128) <= retval_2)) (PreH21 : (retval_2 <= 127)) (PreH22 : (retval = (lane8 (a_pre) (0)))) (PreH23 : ((-128) <= retval)) (PreH24 : (retval <= 127)) ,
  ((( &( "b0" ) )) # Char  |->_)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_9_aux := 
forall (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (retval_8 = (lane8 (a_pre) (7)))) (PreH2 : ((-128) <= retval_8)) (PreH3 : (retval_8 <= 127)) (PreH4 : (retval_7 = (lane8 (a_pre) (6)))) (PreH5 : ((-128) <= retval_7)) (PreH6 : (retval_7 <= 127)) (PreH7 : (retval_6 = (lane8 (a_pre) (5)))) (PreH8 : ((-128) <= retval_6)) (PreH9 : (retval_6 <= 127)) (PreH10 : (retval_5 = (lane8 (a_pre) (4)))) (PreH11 : ((-128) <= retval_5)) (PreH12 : (retval_5 <= 127)) (PreH13 : (retval_4 = (lane8 (a_pre) (3)))) (PreH14 : ((-128) <= retval_4)) (PreH15 : (retval_4 <= 127)) (PreH16 : (retval_3 = (lane8 (a_pre) (2)))) (PreH17 : ((-128) <= retval_3)) (PreH18 : (retval_3 <= 127)) (PreH19 : (retval_2 = (lane8 (a_pre) (1)))) (PreH20 : ((-128) <= retval_2)) (PreH21 : (retval_2 <= 127)) (PreH22 : (retval = (lane8 (a_pre) (0)))) (PreH23 : ((-128) <= retval)) (PreH24 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 0) ” 
  &&  “ (0 < 8) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_9 := vpmax_s8_partial_solve_wit_9_pure -> vpmax_s8_partial_solve_wit_9_aux.

Definition vpmax_s8_partial_solve_wit_10_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (PreH1 : (retval_9 = (lane8 (b_pre) (0)))) (PreH2 : ((-128) <= retval_9)) (PreH3 : (retval_9 <= 127)) (PreH4 : (retval_8 = (lane8 (a_pre) (7)))) (PreH5 : ((-128) <= retval_8)) (PreH6 : (retval_8 <= 127)) (PreH7 : (retval_7 = (lane8 (a_pre) (6)))) (PreH8 : ((-128) <= retval_7)) (PreH9 : (retval_7 <= 127)) (PreH10 : (retval_6 = (lane8 (a_pre) (5)))) (PreH11 : ((-128) <= retval_6)) (PreH12 : (retval_6 <= 127)) (PreH13 : (retval_5 = (lane8 (a_pre) (4)))) (PreH14 : ((-128) <= retval_5)) (PreH15 : (retval_5 <= 127)) (PreH16 : (retval_4 = (lane8 (a_pre) (3)))) (PreH17 : ((-128) <= retval_4)) (PreH18 : (retval_4 <= 127)) (PreH19 : (retval_3 = (lane8 (a_pre) (2)))) (PreH20 : ((-128) <= retval_3)) (PreH21 : (retval_3 <= 127)) (PreH22 : (retval_2 = (lane8 (a_pre) (1)))) (PreH23 : ((-128) <= retval_2)) (PreH24 : (retval_2 <= 127)) (PreH25 : (retval = (lane8 (a_pre) (0)))) (PreH26 : ((-128) <= retval)) (PreH27 : (retval <= 127)) ,
  ((( &( "b1" ) )) # Char  |->_)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 1) ” 
  &&  “ (1 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_10_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (PreH1 : (retval_9 = (lane8 (b_pre) (0)))) (PreH2 : ((-128) <= retval_9)) (PreH3 : (retval_9 <= 127)) (PreH4 : (retval_8 = (lane8 (a_pre) (7)))) (PreH5 : ((-128) <= retval_8)) (PreH6 : (retval_8 <= 127)) (PreH7 : (retval_7 = (lane8 (a_pre) (6)))) (PreH8 : ((-128) <= retval_7)) (PreH9 : (retval_7 <= 127)) (PreH10 : (retval_6 = (lane8 (a_pre) (5)))) (PreH11 : ((-128) <= retval_6)) (PreH12 : (retval_6 <= 127)) (PreH13 : (retval_5 = (lane8 (a_pre) (4)))) (PreH14 : ((-128) <= retval_5)) (PreH15 : (retval_5 <= 127)) (PreH16 : (retval_4 = (lane8 (a_pre) (3)))) (PreH17 : ((-128) <= retval_4)) (PreH18 : (retval_4 <= 127)) (PreH19 : (retval_3 = (lane8 (a_pre) (2)))) (PreH20 : ((-128) <= retval_3)) (PreH21 : (retval_3 <= 127)) (PreH22 : (retval_2 = (lane8 (a_pre) (1)))) (PreH23 : ((-128) <= retval_2)) (PreH24 : (retval_2 <= 127)) (PreH25 : (retval = (lane8 (a_pre) (0)))) (PreH26 : ((-128) <= retval)) (PreH27 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 1) ” 
  &&  “ (1 < 8) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_10 := vpmax_s8_partial_solve_wit_10_pure -> vpmax_s8_partial_solve_wit_10_aux.

Definition vpmax_s8_partial_solve_wit_11_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (PreH1 : (retval_10 = (lane8 (b_pre) (1)))) (PreH2 : ((-128) <= retval_10)) (PreH3 : (retval_10 <= 127)) (PreH4 : (retval_9 = (lane8 (b_pre) (0)))) (PreH5 : ((-128) <= retval_9)) (PreH6 : (retval_9 <= 127)) (PreH7 : (retval_8 = (lane8 (a_pre) (7)))) (PreH8 : ((-128) <= retval_8)) (PreH9 : (retval_8 <= 127)) (PreH10 : (retval_7 = (lane8 (a_pre) (6)))) (PreH11 : ((-128) <= retval_7)) (PreH12 : (retval_7 <= 127)) (PreH13 : (retval_6 = (lane8 (a_pre) (5)))) (PreH14 : ((-128) <= retval_6)) (PreH15 : (retval_6 <= 127)) (PreH16 : (retval_5 = (lane8 (a_pre) (4)))) (PreH17 : ((-128) <= retval_5)) (PreH18 : (retval_5 <= 127)) (PreH19 : (retval_4 = (lane8 (a_pre) (3)))) (PreH20 : ((-128) <= retval_4)) (PreH21 : (retval_4 <= 127)) (PreH22 : (retval_3 = (lane8 (a_pre) (2)))) (PreH23 : ((-128) <= retval_3)) (PreH24 : (retval_3 <= 127)) (PreH25 : (retval_2 = (lane8 (a_pre) (1)))) (PreH26 : ((-128) <= retval_2)) (PreH27 : (retval_2 <= 127)) (PreH28 : (retval = (lane8 (a_pre) (0)))) (PreH29 : ((-128) <= retval)) (PreH30 : (retval <= 127)) ,
  ((( &( "b2" ) )) # Char  |->_)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 2) ” 
  &&  “ (2 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_11_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (PreH1 : (retval_10 = (lane8 (b_pre) (1)))) (PreH2 : ((-128) <= retval_10)) (PreH3 : (retval_10 <= 127)) (PreH4 : (retval_9 = (lane8 (b_pre) (0)))) (PreH5 : ((-128) <= retval_9)) (PreH6 : (retval_9 <= 127)) (PreH7 : (retval_8 = (lane8 (a_pre) (7)))) (PreH8 : ((-128) <= retval_8)) (PreH9 : (retval_8 <= 127)) (PreH10 : (retval_7 = (lane8 (a_pre) (6)))) (PreH11 : ((-128) <= retval_7)) (PreH12 : (retval_7 <= 127)) (PreH13 : (retval_6 = (lane8 (a_pre) (5)))) (PreH14 : ((-128) <= retval_6)) (PreH15 : (retval_6 <= 127)) (PreH16 : (retval_5 = (lane8 (a_pre) (4)))) (PreH17 : ((-128) <= retval_5)) (PreH18 : (retval_5 <= 127)) (PreH19 : (retval_4 = (lane8 (a_pre) (3)))) (PreH20 : ((-128) <= retval_4)) (PreH21 : (retval_4 <= 127)) (PreH22 : (retval_3 = (lane8 (a_pre) (2)))) (PreH23 : ((-128) <= retval_3)) (PreH24 : (retval_3 <= 127)) (PreH25 : (retval_2 = (lane8 (a_pre) (1)))) (PreH26 : ((-128) <= retval_2)) (PreH27 : (retval_2 <= 127)) (PreH28 : (retval = (lane8 (a_pre) (0)))) (PreH29 : ((-128) <= retval)) (PreH30 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 2) ” 
  &&  “ (2 < 8) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_11 := vpmax_s8_partial_solve_wit_11_pure -> vpmax_s8_partial_solve_wit_11_aux.

Definition vpmax_s8_partial_solve_wit_12_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (PreH1 : (retval_11 = (lane8 (b_pre) (2)))) (PreH2 : ((-128) <= retval_11)) (PreH3 : (retval_11 <= 127)) (PreH4 : (retval_10 = (lane8 (b_pre) (1)))) (PreH5 : ((-128) <= retval_10)) (PreH6 : (retval_10 <= 127)) (PreH7 : (retval_9 = (lane8 (b_pre) (0)))) (PreH8 : ((-128) <= retval_9)) (PreH9 : (retval_9 <= 127)) (PreH10 : (retval_8 = (lane8 (a_pre) (7)))) (PreH11 : ((-128) <= retval_8)) (PreH12 : (retval_8 <= 127)) (PreH13 : (retval_7 = (lane8 (a_pre) (6)))) (PreH14 : ((-128) <= retval_7)) (PreH15 : (retval_7 <= 127)) (PreH16 : (retval_6 = (lane8 (a_pre) (5)))) (PreH17 : ((-128) <= retval_6)) (PreH18 : (retval_6 <= 127)) (PreH19 : (retval_5 = (lane8 (a_pre) (4)))) (PreH20 : ((-128) <= retval_5)) (PreH21 : (retval_5 <= 127)) (PreH22 : (retval_4 = (lane8 (a_pre) (3)))) (PreH23 : ((-128) <= retval_4)) (PreH24 : (retval_4 <= 127)) (PreH25 : (retval_3 = (lane8 (a_pre) (2)))) (PreH26 : ((-128) <= retval_3)) (PreH27 : (retval_3 <= 127)) (PreH28 : (retval_2 = (lane8 (a_pre) (1)))) (PreH29 : ((-128) <= retval_2)) (PreH30 : (retval_2 <= 127)) (PreH31 : (retval = (lane8 (a_pre) (0)))) (PreH32 : ((-128) <= retval)) (PreH33 : (retval <= 127)) ,
  ((( &( "b3" ) )) # Char  |->_)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 3) ” 
  &&  “ (3 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_12_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (PreH1 : (retval_11 = (lane8 (b_pre) (2)))) (PreH2 : ((-128) <= retval_11)) (PreH3 : (retval_11 <= 127)) (PreH4 : (retval_10 = (lane8 (b_pre) (1)))) (PreH5 : ((-128) <= retval_10)) (PreH6 : (retval_10 <= 127)) (PreH7 : (retval_9 = (lane8 (b_pre) (0)))) (PreH8 : ((-128) <= retval_9)) (PreH9 : (retval_9 <= 127)) (PreH10 : (retval_8 = (lane8 (a_pre) (7)))) (PreH11 : ((-128) <= retval_8)) (PreH12 : (retval_8 <= 127)) (PreH13 : (retval_7 = (lane8 (a_pre) (6)))) (PreH14 : ((-128) <= retval_7)) (PreH15 : (retval_7 <= 127)) (PreH16 : (retval_6 = (lane8 (a_pre) (5)))) (PreH17 : ((-128) <= retval_6)) (PreH18 : (retval_6 <= 127)) (PreH19 : (retval_5 = (lane8 (a_pre) (4)))) (PreH20 : ((-128) <= retval_5)) (PreH21 : (retval_5 <= 127)) (PreH22 : (retval_4 = (lane8 (a_pre) (3)))) (PreH23 : ((-128) <= retval_4)) (PreH24 : (retval_4 <= 127)) (PreH25 : (retval_3 = (lane8 (a_pre) (2)))) (PreH26 : ((-128) <= retval_3)) (PreH27 : (retval_3 <= 127)) (PreH28 : (retval_2 = (lane8 (a_pre) (1)))) (PreH29 : ((-128) <= retval_2)) (PreH30 : (retval_2 <= 127)) (PreH31 : (retval = (lane8 (a_pre) (0)))) (PreH32 : ((-128) <= retval)) (PreH33 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 3) ” 
  &&  “ (3 < 8) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_12 := vpmax_s8_partial_solve_wit_12_pure -> vpmax_s8_partial_solve_wit_12_aux.

Definition vpmax_s8_partial_solve_wit_13_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (PreH1 : (retval_12 = (lane8 (b_pre) (3)))) (PreH2 : ((-128) <= retval_12)) (PreH3 : (retval_12 <= 127)) (PreH4 : (retval_11 = (lane8 (b_pre) (2)))) (PreH5 : ((-128) <= retval_11)) (PreH6 : (retval_11 <= 127)) (PreH7 : (retval_10 = (lane8 (b_pre) (1)))) (PreH8 : ((-128) <= retval_10)) (PreH9 : (retval_10 <= 127)) (PreH10 : (retval_9 = (lane8 (b_pre) (0)))) (PreH11 : ((-128) <= retval_9)) (PreH12 : (retval_9 <= 127)) (PreH13 : (retval_8 = (lane8 (a_pre) (7)))) (PreH14 : ((-128) <= retval_8)) (PreH15 : (retval_8 <= 127)) (PreH16 : (retval_7 = (lane8 (a_pre) (6)))) (PreH17 : ((-128) <= retval_7)) (PreH18 : (retval_7 <= 127)) (PreH19 : (retval_6 = (lane8 (a_pre) (5)))) (PreH20 : ((-128) <= retval_6)) (PreH21 : (retval_6 <= 127)) (PreH22 : (retval_5 = (lane8 (a_pre) (4)))) (PreH23 : ((-128) <= retval_5)) (PreH24 : (retval_5 <= 127)) (PreH25 : (retval_4 = (lane8 (a_pre) (3)))) (PreH26 : ((-128) <= retval_4)) (PreH27 : (retval_4 <= 127)) (PreH28 : (retval_3 = (lane8 (a_pre) (2)))) (PreH29 : ((-128) <= retval_3)) (PreH30 : (retval_3 <= 127)) (PreH31 : (retval_2 = (lane8 (a_pre) (1)))) (PreH32 : ((-128) <= retval_2)) (PreH33 : (retval_2 <= 127)) (PreH34 : (retval = (lane8 (a_pre) (0)))) (PreH35 : ((-128) <= retval)) (PreH36 : (retval <= 127)) ,
  ((( &( "b4" ) )) # Char  |->_)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 4) ” 
  &&  “ (4 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_13_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (PreH1 : (retval_12 = (lane8 (b_pre) (3)))) (PreH2 : ((-128) <= retval_12)) (PreH3 : (retval_12 <= 127)) (PreH4 : (retval_11 = (lane8 (b_pre) (2)))) (PreH5 : ((-128) <= retval_11)) (PreH6 : (retval_11 <= 127)) (PreH7 : (retval_10 = (lane8 (b_pre) (1)))) (PreH8 : ((-128) <= retval_10)) (PreH9 : (retval_10 <= 127)) (PreH10 : (retval_9 = (lane8 (b_pre) (0)))) (PreH11 : ((-128) <= retval_9)) (PreH12 : (retval_9 <= 127)) (PreH13 : (retval_8 = (lane8 (a_pre) (7)))) (PreH14 : ((-128) <= retval_8)) (PreH15 : (retval_8 <= 127)) (PreH16 : (retval_7 = (lane8 (a_pre) (6)))) (PreH17 : ((-128) <= retval_7)) (PreH18 : (retval_7 <= 127)) (PreH19 : (retval_6 = (lane8 (a_pre) (5)))) (PreH20 : ((-128) <= retval_6)) (PreH21 : (retval_6 <= 127)) (PreH22 : (retval_5 = (lane8 (a_pre) (4)))) (PreH23 : ((-128) <= retval_5)) (PreH24 : (retval_5 <= 127)) (PreH25 : (retval_4 = (lane8 (a_pre) (3)))) (PreH26 : ((-128) <= retval_4)) (PreH27 : (retval_4 <= 127)) (PreH28 : (retval_3 = (lane8 (a_pre) (2)))) (PreH29 : ((-128) <= retval_3)) (PreH30 : (retval_3 <= 127)) (PreH31 : (retval_2 = (lane8 (a_pre) (1)))) (PreH32 : ((-128) <= retval_2)) (PreH33 : (retval_2 <= 127)) (PreH34 : (retval = (lane8 (a_pre) (0)))) (PreH35 : ((-128) <= retval)) (PreH36 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 4) ” 
  &&  “ (4 < 8) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_13 := vpmax_s8_partial_solve_wit_13_pure -> vpmax_s8_partial_solve_wit_13_aux.

Definition vpmax_s8_partial_solve_wit_14_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (PreH1 : (retval_13 = (lane8 (b_pre) (4)))) (PreH2 : ((-128) <= retval_13)) (PreH3 : (retval_13 <= 127)) (PreH4 : (retval_12 = (lane8 (b_pre) (3)))) (PreH5 : ((-128) <= retval_12)) (PreH6 : (retval_12 <= 127)) (PreH7 : (retval_11 = (lane8 (b_pre) (2)))) (PreH8 : ((-128) <= retval_11)) (PreH9 : (retval_11 <= 127)) (PreH10 : (retval_10 = (lane8 (b_pre) (1)))) (PreH11 : ((-128) <= retval_10)) (PreH12 : (retval_10 <= 127)) (PreH13 : (retval_9 = (lane8 (b_pre) (0)))) (PreH14 : ((-128) <= retval_9)) (PreH15 : (retval_9 <= 127)) (PreH16 : (retval_8 = (lane8 (a_pre) (7)))) (PreH17 : ((-128) <= retval_8)) (PreH18 : (retval_8 <= 127)) (PreH19 : (retval_7 = (lane8 (a_pre) (6)))) (PreH20 : ((-128) <= retval_7)) (PreH21 : (retval_7 <= 127)) (PreH22 : (retval_6 = (lane8 (a_pre) (5)))) (PreH23 : ((-128) <= retval_6)) (PreH24 : (retval_6 <= 127)) (PreH25 : (retval_5 = (lane8 (a_pre) (4)))) (PreH26 : ((-128) <= retval_5)) (PreH27 : (retval_5 <= 127)) (PreH28 : (retval_4 = (lane8 (a_pre) (3)))) (PreH29 : ((-128) <= retval_4)) (PreH30 : (retval_4 <= 127)) (PreH31 : (retval_3 = (lane8 (a_pre) (2)))) (PreH32 : ((-128) <= retval_3)) (PreH33 : (retval_3 <= 127)) (PreH34 : (retval_2 = (lane8 (a_pre) (1)))) (PreH35 : ((-128) <= retval_2)) (PreH36 : (retval_2 <= 127)) (PreH37 : (retval = (lane8 (a_pre) (0)))) (PreH38 : ((-128) <= retval)) (PreH39 : (retval <= 127)) ,
  ((( &( "b5" ) )) # Char  |->_)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 5) ” 
  &&  “ (5 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_14_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (PreH1 : (retval_13 = (lane8 (b_pre) (4)))) (PreH2 : ((-128) <= retval_13)) (PreH3 : (retval_13 <= 127)) (PreH4 : (retval_12 = (lane8 (b_pre) (3)))) (PreH5 : ((-128) <= retval_12)) (PreH6 : (retval_12 <= 127)) (PreH7 : (retval_11 = (lane8 (b_pre) (2)))) (PreH8 : ((-128) <= retval_11)) (PreH9 : (retval_11 <= 127)) (PreH10 : (retval_10 = (lane8 (b_pre) (1)))) (PreH11 : ((-128) <= retval_10)) (PreH12 : (retval_10 <= 127)) (PreH13 : (retval_9 = (lane8 (b_pre) (0)))) (PreH14 : ((-128) <= retval_9)) (PreH15 : (retval_9 <= 127)) (PreH16 : (retval_8 = (lane8 (a_pre) (7)))) (PreH17 : ((-128) <= retval_8)) (PreH18 : (retval_8 <= 127)) (PreH19 : (retval_7 = (lane8 (a_pre) (6)))) (PreH20 : ((-128) <= retval_7)) (PreH21 : (retval_7 <= 127)) (PreH22 : (retval_6 = (lane8 (a_pre) (5)))) (PreH23 : ((-128) <= retval_6)) (PreH24 : (retval_6 <= 127)) (PreH25 : (retval_5 = (lane8 (a_pre) (4)))) (PreH26 : ((-128) <= retval_5)) (PreH27 : (retval_5 <= 127)) (PreH28 : (retval_4 = (lane8 (a_pre) (3)))) (PreH29 : ((-128) <= retval_4)) (PreH30 : (retval_4 <= 127)) (PreH31 : (retval_3 = (lane8 (a_pre) (2)))) (PreH32 : ((-128) <= retval_3)) (PreH33 : (retval_3 <= 127)) (PreH34 : (retval_2 = (lane8 (a_pre) (1)))) (PreH35 : ((-128) <= retval_2)) (PreH36 : (retval_2 <= 127)) (PreH37 : (retval = (lane8 (a_pre) (0)))) (PreH38 : ((-128) <= retval)) (PreH39 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 5) ” 
  &&  “ (5 < 8) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_14 := vpmax_s8_partial_solve_wit_14_pure -> vpmax_s8_partial_solve_wit_14_aux.

Definition vpmax_s8_partial_solve_wit_15_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (PreH1 : (retval_14 = (lane8 (b_pre) (5)))) (PreH2 : ((-128) <= retval_14)) (PreH3 : (retval_14 <= 127)) (PreH4 : (retval_13 = (lane8 (b_pre) (4)))) (PreH5 : ((-128) <= retval_13)) (PreH6 : (retval_13 <= 127)) (PreH7 : (retval_12 = (lane8 (b_pre) (3)))) (PreH8 : ((-128) <= retval_12)) (PreH9 : (retval_12 <= 127)) (PreH10 : (retval_11 = (lane8 (b_pre) (2)))) (PreH11 : ((-128) <= retval_11)) (PreH12 : (retval_11 <= 127)) (PreH13 : (retval_10 = (lane8 (b_pre) (1)))) (PreH14 : ((-128) <= retval_10)) (PreH15 : (retval_10 <= 127)) (PreH16 : (retval_9 = (lane8 (b_pre) (0)))) (PreH17 : ((-128) <= retval_9)) (PreH18 : (retval_9 <= 127)) (PreH19 : (retval_8 = (lane8 (a_pre) (7)))) (PreH20 : ((-128) <= retval_8)) (PreH21 : (retval_8 <= 127)) (PreH22 : (retval_7 = (lane8 (a_pre) (6)))) (PreH23 : ((-128) <= retval_7)) (PreH24 : (retval_7 <= 127)) (PreH25 : (retval_6 = (lane8 (a_pre) (5)))) (PreH26 : ((-128) <= retval_6)) (PreH27 : (retval_6 <= 127)) (PreH28 : (retval_5 = (lane8 (a_pre) (4)))) (PreH29 : ((-128) <= retval_5)) (PreH30 : (retval_5 <= 127)) (PreH31 : (retval_4 = (lane8 (a_pre) (3)))) (PreH32 : ((-128) <= retval_4)) (PreH33 : (retval_4 <= 127)) (PreH34 : (retval_3 = (lane8 (a_pre) (2)))) (PreH35 : ((-128) <= retval_3)) (PreH36 : (retval_3 <= 127)) (PreH37 : (retval_2 = (lane8 (a_pre) (1)))) (PreH38 : ((-128) <= retval_2)) (PreH39 : (retval_2 <= 127)) (PreH40 : (retval = (lane8 (a_pre) (0)))) (PreH41 : ((-128) <= retval)) (PreH42 : (retval <= 127)) ,
  ((( &( "b6" ) )) # Char  |->_)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 6) ” 
  &&  “ (6 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_15_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (PreH1 : (retval_14 = (lane8 (b_pre) (5)))) (PreH2 : ((-128) <= retval_14)) (PreH3 : (retval_14 <= 127)) (PreH4 : (retval_13 = (lane8 (b_pre) (4)))) (PreH5 : ((-128) <= retval_13)) (PreH6 : (retval_13 <= 127)) (PreH7 : (retval_12 = (lane8 (b_pre) (3)))) (PreH8 : ((-128) <= retval_12)) (PreH9 : (retval_12 <= 127)) (PreH10 : (retval_11 = (lane8 (b_pre) (2)))) (PreH11 : ((-128) <= retval_11)) (PreH12 : (retval_11 <= 127)) (PreH13 : (retval_10 = (lane8 (b_pre) (1)))) (PreH14 : ((-128) <= retval_10)) (PreH15 : (retval_10 <= 127)) (PreH16 : (retval_9 = (lane8 (b_pre) (0)))) (PreH17 : ((-128) <= retval_9)) (PreH18 : (retval_9 <= 127)) (PreH19 : (retval_8 = (lane8 (a_pre) (7)))) (PreH20 : ((-128) <= retval_8)) (PreH21 : (retval_8 <= 127)) (PreH22 : (retval_7 = (lane8 (a_pre) (6)))) (PreH23 : ((-128) <= retval_7)) (PreH24 : (retval_7 <= 127)) (PreH25 : (retval_6 = (lane8 (a_pre) (5)))) (PreH26 : ((-128) <= retval_6)) (PreH27 : (retval_6 <= 127)) (PreH28 : (retval_5 = (lane8 (a_pre) (4)))) (PreH29 : ((-128) <= retval_5)) (PreH30 : (retval_5 <= 127)) (PreH31 : (retval_4 = (lane8 (a_pre) (3)))) (PreH32 : ((-128) <= retval_4)) (PreH33 : (retval_4 <= 127)) (PreH34 : (retval_3 = (lane8 (a_pre) (2)))) (PreH35 : ((-128) <= retval_3)) (PreH36 : (retval_3 <= 127)) (PreH37 : (retval_2 = (lane8 (a_pre) (1)))) (PreH38 : ((-128) <= retval_2)) (PreH39 : (retval_2 <= 127)) (PreH40 : (retval = (lane8 (a_pre) (0)))) (PreH41 : ((-128) <= retval)) (PreH42 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 6) ” 
  &&  “ (6 < 8) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_15 := vpmax_s8_partial_solve_wit_15_pure -> vpmax_s8_partial_solve_wit_15_aux.

Definition vpmax_s8_partial_solve_wit_16_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (PreH1 : (retval_15 = (lane8 (b_pre) (6)))) (PreH2 : ((-128) <= retval_15)) (PreH3 : (retval_15 <= 127)) (PreH4 : (retval_14 = (lane8 (b_pre) (5)))) (PreH5 : ((-128) <= retval_14)) (PreH6 : (retval_14 <= 127)) (PreH7 : (retval_13 = (lane8 (b_pre) (4)))) (PreH8 : ((-128) <= retval_13)) (PreH9 : (retval_13 <= 127)) (PreH10 : (retval_12 = (lane8 (b_pre) (3)))) (PreH11 : ((-128) <= retval_12)) (PreH12 : (retval_12 <= 127)) (PreH13 : (retval_11 = (lane8 (b_pre) (2)))) (PreH14 : ((-128) <= retval_11)) (PreH15 : (retval_11 <= 127)) (PreH16 : (retval_10 = (lane8 (b_pre) (1)))) (PreH17 : ((-128) <= retval_10)) (PreH18 : (retval_10 <= 127)) (PreH19 : (retval_9 = (lane8 (b_pre) (0)))) (PreH20 : ((-128) <= retval_9)) (PreH21 : (retval_9 <= 127)) (PreH22 : (retval_8 = (lane8 (a_pre) (7)))) (PreH23 : ((-128) <= retval_8)) (PreH24 : (retval_8 <= 127)) (PreH25 : (retval_7 = (lane8 (a_pre) (6)))) (PreH26 : ((-128) <= retval_7)) (PreH27 : (retval_7 <= 127)) (PreH28 : (retval_6 = (lane8 (a_pre) (5)))) (PreH29 : ((-128) <= retval_6)) (PreH30 : (retval_6 <= 127)) (PreH31 : (retval_5 = (lane8 (a_pre) (4)))) (PreH32 : ((-128) <= retval_5)) (PreH33 : (retval_5 <= 127)) (PreH34 : (retval_4 = (lane8 (a_pre) (3)))) (PreH35 : ((-128) <= retval_4)) (PreH36 : (retval_4 <= 127)) (PreH37 : (retval_3 = (lane8 (a_pre) (2)))) (PreH38 : ((-128) <= retval_3)) (PreH39 : (retval_3 <= 127)) (PreH40 : (retval_2 = (lane8 (a_pre) (1)))) (PreH41 : ((-128) <= retval_2)) (PreH42 : (retval_2 <= 127)) (PreH43 : (retval = (lane8 (a_pre) (0)))) (PreH44 : ((-128) <= retval)) (PreH45 : (retval <= 127)) ,
  ((( &( "b7" ) )) # Char  |->_)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (0 <= 7) ” 
  &&  “ (7 < 8) ”
.

Definition vpmax_s8_partial_solve_wit_16_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (PreH1 : (retval_15 = (lane8 (b_pre) (6)))) (PreH2 : ((-128) <= retval_15)) (PreH3 : (retval_15 <= 127)) (PreH4 : (retval_14 = (lane8 (b_pre) (5)))) (PreH5 : ((-128) <= retval_14)) (PreH6 : (retval_14 <= 127)) (PreH7 : (retval_13 = (lane8 (b_pre) (4)))) (PreH8 : ((-128) <= retval_13)) (PreH9 : (retval_13 <= 127)) (PreH10 : (retval_12 = (lane8 (b_pre) (3)))) (PreH11 : ((-128) <= retval_12)) (PreH12 : (retval_12 <= 127)) (PreH13 : (retval_11 = (lane8 (b_pre) (2)))) (PreH14 : ((-128) <= retval_11)) (PreH15 : (retval_11 <= 127)) (PreH16 : (retval_10 = (lane8 (b_pre) (1)))) (PreH17 : ((-128) <= retval_10)) (PreH18 : (retval_10 <= 127)) (PreH19 : (retval_9 = (lane8 (b_pre) (0)))) (PreH20 : ((-128) <= retval_9)) (PreH21 : (retval_9 <= 127)) (PreH22 : (retval_8 = (lane8 (a_pre) (7)))) (PreH23 : ((-128) <= retval_8)) (PreH24 : (retval_8 <= 127)) (PreH25 : (retval_7 = (lane8 (a_pre) (6)))) (PreH26 : ((-128) <= retval_7)) (PreH27 : (retval_7 <= 127)) (PreH28 : (retval_6 = (lane8 (a_pre) (5)))) (PreH29 : ((-128) <= retval_6)) (PreH30 : (retval_6 <= 127)) (PreH31 : (retval_5 = (lane8 (a_pre) (4)))) (PreH32 : ((-128) <= retval_5)) (PreH33 : (retval_5 <= 127)) (PreH34 : (retval_4 = (lane8 (a_pre) (3)))) (PreH35 : ((-128) <= retval_4)) (PreH36 : (retval_4 <= 127)) (PreH37 : (retval_3 = (lane8 (a_pre) (2)))) (PreH38 : ((-128) <= retval_3)) (PreH39 : (retval_3 <= 127)) (PreH40 : (retval_2 = (lane8 (a_pre) (1)))) (PreH41 : ((-128) <= retval_2)) (PreH42 : (retval_2 <= 127)) (PreH43 : (retval = (lane8 (a_pre) (0)))) (PreH44 : ((-128) <= retval)) (PreH45 : (retval <= 127)) ,
  TT && emp 
|--
  “ (0 <= 7) ” 
  &&  “ (7 < 8) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_16 := vpmax_s8_partial_solve_wit_16_pure -> vpmax_s8_partial_solve_wit_16_aux.

Definition vpmax_s8_partial_solve_wit_17_pure := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (PreH1 : (retval_16 = (lane8 (b_pre) (7)))) (PreH2 : ((-128) <= retval_16)) (PreH3 : (retval_16 <= 127)) (PreH4 : (retval_15 = (lane8 (b_pre) (6)))) (PreH5 : ((-128) <= retval_15)) (PreH6 : (retval_15 <= 127)) (PreH7 : (retval_14 = (lane8 (b_pre) (5)))) (PreH8 : ((-128) <= retval_14)) (PreH9 : (retval_14 <= 127)) (PreH10 : (retval_13 = (lane8 (b_pre) (4)))) (PreH11 : ((-128) <= retval_13)) (PreH12 : (retval_13 <= 127)) (PreH13 : (retval_12 = (lane8 (b_pre) (3)))) (PreH14 : ((-128) <= retval_12)) (PreH15 : (retval_12 <= 127)) (PreH16 : (retval_11 = (lane8 (b_pre) (2)))) (PreH17 : ((-128) <= retval_11)) (PreH18 : (retval_11 <= 127)) (PreH19 : (retval_10 = (lane8 (b_pre) (1)))) (PreH20 : ((-128) <= retval_10)) (PreH21 : (retval_10 <= 127)) (PreH22 : (retval_9 = (lane8 (b_pre) (0)))) (PreH23 : ((-128) <= retval_9)) (PreH24 : (retval_9 <= 127)) (PreH25 : (retval_8 = (lane8 (a_pre) (7)))) (PreH26 : ((-128) <= retval_8)) (PreH27 : (retval_8 <= 127)) (PreH28 : (retval_7 = (lane8 (a_pre) (6)))) (PreH29 : ((-128) <= retval_7)) (PreH30 : (retval_7 <= 127)) (PreH31 : (retval_6 = (lane8 (a_pre) (5)))) (PreH32 : ((-128) <= retval_6)) (PreH33 : (retval_6 <= 127)) (PreH34 : (retval_5 = (lane8 (a_pre) (4)))) (PreH35 : ((-128) <= retval_5)) (PreH36 : (retval_5 <= 127)) (PreH37 : (retval_4 = (lane8 (a_pre) (3)))) (PreH38 : ((-128) <= retval_4)) (PreH39 : (retval_4 <= 127)) (PreH40 : (retval_3 = (lane8 (a_pre) (2)))) (PreH41 : ((-128) <= retval_3)) (PreH42 : (retval_3 <= 127)) (PreH43 : (retval_2 = (lane8 (a_pre) (1)))) (PreH44 : ((-128) <= retval_2)) (PreH45 : (retval_2 <= 127)) (PreH46 : (retval = (lane8 (a_pre) (0)))) (PreH47 : ((-128) <= retval)) (PreH48 : (retval <= 127)) ,
  ((( &( "p0" ) )) # Char  |->_)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_4)
  **  ((( &( "a2" ) )) # Char  |-> retval_3)
  **  ((( &( "a1" ) )) # Char  |-> retval_2)
  **  ((( &( "a0" ) )) # Char  |-> retval)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_17_aux := 
forall (b_pre: Z) (a_pre: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (PreH1 : (retval_16 = (lane8 (b_pre) (7)))) (PreH2 : ((-128) <= retval_16)) (PreH3 : (retval_16 <= 127)) (PreH4 : (retval_15 = (lane8 (b_pre) (6)))) (PreH5 : ((-128) <= retval_15)) (PreH6 : (retval_15 <= 127)) (PreH7 : (retval_14 = (lane8 (b_pre) (5)))) (PreH8 : ((-128) <= retval_14)) (PreH9 : (retval_14 <= 127)) (PreH10 : (retval_13 = (lane8 (b_pre) (4)))) (PreH11 : ((-128) <= retval_13)) (PreH12 : (retval_13 <= 127)) (PreH13 : (retval_12 = (lane8 (b_pre) (3)))) (PreH14 : ((-128) <= retval_12)) (PreH15 : (retval_12 <= 127)) (PreH16 : (retval_11 = (lane8 (b_pre) (2)))) (PreH17 : ((-128) <= retval_11)) (PreH18 : (retval_11 <= 127)) (PreH19 : (retval_10 = (lane8 (b_pre) (1)))) (PreH20 : ((-128) <= retval_10)) (PreH21 : (retval_10 <= 127)) (PreH22 : (retval_9 = (lane8 (b_pre) (0)))) (PreH23 : ((-128) <= retval_9)) (PreH24 : (retval_9 <= 127)) (PreH25 : (retval_8 = (lane8 (a_pre) (7)))) (PreH26 : ((-128) <= retval_8)) (PreH27 : (retval_8 <= 127)) (PreH28 : (retval_7 = (lane8 (a_pre) (6)))) (PreH29 : ((-128) <= retval_7)) (PreH30 : (retval_7 <= 127)) (PreH31 : (retval_6 = (lane8 (a_pre) (5)))) (PreH32 : ((-128) <= retval_6)) (PreH33 : (retval_6 <= 127)) (PreH34 : (retval_5 = (lane8 (a_pre) (4)))) (PreH35 : ((-128) <= retval_5)) (PreH36 : (retval_5 <= 127)) (PreH37 : (retval_4 = (lane8 (a_pre) (3)))) (PreH38 : ((-128) <= retval_4)) (PreH39 : (retval_4 <= 127)) (PreH40 : (retval_3 = (lane8 (a_pre) (2)))) (PreH41 : ((-128) <= retval_3)) (PreH42 : (retval_3 <= 127)) (PreH43 : (retval_2 = (lane8 (a_pre) (1)))) (PreH44 : ((-128) <= retval_2)) (PreH45 : (retval_2 <= 127)) (PreH46 : (retval = (lane8 (a_pre) (0)))) (PreH47 : ((-128) <= retval)) (PreH48 : (retval <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_17 := vpmax_s8_partial_solve_wit_17_pure -> vpmax_s8_partial_solve_wit_17_aux.

Definition vpmax_s8_partial_solve_wit_18_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval: Z) (retval_2: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (PreH1 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH2 : (retval_16 = (lane8 (b_pre) (7)))) (PreH3 : ((-128) <= retval_16)) (PreH4 : (retval_16 <= 127)) (PreH5 : (retval_15 = (lane8 (b_pre) (6)))) (PreH6 : ((-128) <= retval_15)) (PreH7 : (retval_15 <= 127)) (PreH8 : (retval_14 = (lane8 (b_pre) (5)))) (PreH9 : ((-128) <= retval_14)) (PreH10 : (retval_14 <= 127)) (PreH11 : (retval_13 = (lane8 (b_pre) (4)))) (PreH12 : ((-128) <= retval_13)) (PreH13 : (retval_13 <= 127)) (PreH14 : (retval_12 = (lane8 (b_pre) (3)))) (PreH15 : ((-128) <= retval_12)) (PreH16 : (retval_12 <= 127)) (PreH17 : (retval_11 = (lane8 (b_pre) (2)))) (PreH18 : ((-128) <= retval_11)) (PreH19 : (retval_11 <= 127)) (PreH20 : (retval_10 = (lane8 (b_pre) (1)))) (PreH21 : ((-128) <= retval_10)) (PreH22 : (retval_10 <= 127)) (PreH23 : (retval_9 = (lane8 (b_pre) (0)))) (PreH24 : ((-128) <= retval_9)) (PreH25 : (retval_9 <= 127)) (PreH26 : (retval_8 = (lane8 (a_pre) (7)))) (PreH27 : ((-128) <= retval_8)) (PreH28 : (retval_8 <= 127)) (PreH29 : (retval_7 = (lane8 (a_pre) (6)))) (PreH30 : ((-128) <= retval_7)) (PreH31 : (retval_7 <= 127)) (PreH32 : (retval_6 = (lane8 (a_pre) (5)))) (PreH33 : ((-128) <= retval_6)) (PreH34 : (retval_6 <= 127)) (PreH35 : (retval_5 = (lane8 (a_pre) (4)))) (PreH36 : ((-128) <= retval_5)) (PreH37 : (retval_5 <= 127)) (PreH38 : (retval_2 = (lane8 (a_pre) (3)))) (PreH39 : ((-128) <= retval_2)) (PreH40 : (retval_2 <= 127)) (PreH41 : (retval = (lane8 (a_pre) (2)))) (PreH42 : ((-128) <= retval)) (PreH43 : (retval <= 127)) (PreH44 : (retval_4 = (lane8 (a_pre) (1)))) (PreH45 : ((-128) <= retval_4)) (PreH46 : (retval_4 <= 127)) (PreH47 : (retval_3 = (lane8 (a_pre) (0)))) (PreH48 : ((-128) <= retval_3)) (PreH49 : (retval_3 <= 127)) ,
  ((( &( "p1" ) )) # Char  |->_)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_6)
  **  ((( &( "a4" ) )) # Char  |-> retval_5)
  **  ((( &( "a3" ) )) # Char  |-> retval_2)
  **  ((( &( "a2" ) )) # Char  |-> retval)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_18_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval: Z) (retval_2: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (PreH1 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH2 : (retval_16 = (lane8 (b_pre) (7)))) (PreH3 : ((-128) <= retval_16)) (PreH4 : (retval_16 <= 127)) (PreH5 : (retval_15 = (lane8 (b_pre) (6)))) (PreH6 : ((-128) <= retval_15)) (PreH7 : (retval_15 <= 127)) (PreH8 : (retval_14 = (lane8 (b_pre) (5)))) (PreH9 : ((-128) <= retval_14)) (PreH10 : (retval_14 <= 127)) (PreH11 : (retval_13 = (lane8 (b_pre) (4)))) (PreH12 : ((-128) <= retval_13)) (PreH13 : (retval_13 <= 127)) (PreH14 : (retval_12 = (lane8 (b_pre) (3)))) (PreH15 : ((-128) <= retval_12)) (PreH16 : (retval_12 <= 127)) (PreH17 : (retval_11 = (lane8 (b_pre) (2)))) (PreH18 : ((-128) <= retval_11)) (PreH19 : (retval_11 <= 127)) (PreH20 : (retval_10 = (lane8 (b_pre) (1)))) (PreH21 : ((-128) <= retval_10)) (PreH22 : (retval_10 <= 127)) (PreH23 : (retval_9 = (lane8 (b_pre) (0)))) (PreH24 : ((-128) <= retval_9)) (PreH25 : (retval_9 <= 127)) (PreH26 : (retval_8 = (lane8 (a_pre) (7)))) (PreH27 : ((-128) <= retval_8)) (PreH28 : (retval_8 <= 127)) (PreH29 : (retval_7 = (lane8 (a_pre) (6)))) (PreH30 : ((-128) <= retval_7)) (PreH31 : (retval_7 <= 127)) (PreH32 : (retval_6 = (lane8 (a_pre) (5)))) (PreH33 : ((-128) <= retval_6)) (PreH34 : (retval_6 <= 127)) (PreH35 : (retval_5 = (lane8 (a_pre) (4)))) (PreH36 : ((-128) <= retval_5)) (PreH37 : (retval_5 <= 127)) (PreH38 : (retval_2 = (lane8 (a_pre) (3)))) (PreH39 : ((-128) <= retval_2)) (PreH40 : (retval_2 <= 127)) (PreH41 : (retval = (lane8 (a_pre) (2)))) (PreH42 : ((-128) <= retval)) (PreH43 : (retval <= 127)) (PreH44 : (retval_4 = (lane8 (a_pre) (1)))) (PreH45 : ((-128) <= retval_4)) (PreH46 : (retval_4 <= 127)) (PreH47 : (retval_3 = (lane8 (a_pre) (0)))) (PreH48 : ((-128) <= retval_3)) (PreH49 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_18 := vpmax_s8_partial_solve_wit_18_pure -> vpmax_s8_partial_solve_wit_18_aux.

Definition vpmax_s8_partial_solve_wit_19_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval: Z) (retval_2: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (PreH1 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH2 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH3 : (retval_16 = (lane8 (b_pre) (7)))) (PreH4 : ((-128) <= retval_16)) (PreH5 : (retval_16 <= 127)) (PreH6 : (retval_15 = (lane8 (b_pre) (6)))) (PreH7 : ((-128) <= retval_15)) (PreH8 : (retval_15 <= 127)) (PreH9 : (retval_14 = (lane8 (b_pre) (5)))) (PreH10 : ((-128) <= retval_14)) (PreH11 : (retval_14 <= 127)) (PreH12 : (retval_13 = (lane8 (b_pre) (4)))) (PreH13 : ((-128) <= retval_13)) (PreH14 : (retval_13 <= 127)) (PreH15 : (retval_12 = (lane8 (b_pre) (3)))) (PreH16 : ((-128) <= retval_12)) (PreH17 : (retval_12 <= 127)) (PreH18 : (retval_11 = (lane8 (b_pre) (2)))) (PreH19 : ((-128) <= retval_11)) (PreH20 : (retval_11 <= 127)) (PreH21 : (retval_10 = (lane8 (b_pre) (1)))) (PreH22 : ((-128) <= retval_10)) (PreH23 : (retval_10 <= 127)) (PreH24 : (retval_9 = (lane8 (b_pre) (0)))) (PreH25 : ((-128) <= retval_9)) (PreH26 : (retval_9 <= 127)) (PreH27 : (retval_8 = (lane8 (a_pre) (7)))) (PreH28 : ((-128) <= retval_8)) (PreH29 : (retval_8 <= 127)) (PreH30 : (retval_7 = (lane8 (a_pre) (6)))) (PreH31 : ((-128) <= retval_7)) (PreH32 : (retval_7 <= 127)) (PreH33 : (retval_2 = (lane8 (a_pre) (5)))) (PreH34 : ((-128) <= retval_2)) (PreH35 : (retval_2 <= 127)) (PreH36 : (retval = (lane8 (a_pre) (4)))) (PreH37 : ((-128) <= retval)) (PreH38 : (retval <= 127)) (PreH39 : (retval_6 = (lane8 (a_pre) (3)))) (PreH40 : ((-128) <= retval_6)) (PreH41 : (retval_6 <= 127)) (PreH42 : (retval_5 = (lane8 (a_pre) (2)))) (PreH43 : ((-128) <= retval_5)) (PreH44 : (retval_5 <= 127)) (PreH45 : (retval_4 = (lane8 (a_pre) (1)))) (PreH46 : ((-128) <= retval_4)) (PreH47 : (retval_4 <= 127)) (PreH48 : (retval_3 = (lane8 (a_pre) (0)))) (PreH49 : ((-128) <= retval_3)) (PreH50 : (retval_3 <= 127)) ,
  ((( &( "p2" ) )) # Char  |->_)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_8)
  **  ((( &( "a6" ) )) # Char  |-> retval_7)
  **  ((( &( "a5" ) )) # Char  |-> retval_2)
  **  ((( &( "a4" ) )) # Char  |-> retval)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_19_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval: Z) (retval_2: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (PreH1 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH2 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH3 : (retval_16 = (lane8 (b_pre) (7)))) (PreH4 : ((-128) <= retval_16)) (PreH5 : (retval_16 <= 127)) (PreH6 : (retval_15 = (lane8 (b_pre) (6)))) (PreH7 : ((-128) <= retval_15)) (PreH8 : (retval_15 <= 127)) (PreH9 : (retval_14 = (lane8 (b_pre) (5)))) (PreH10 : ((-128) <= retval_14)) (PreH11 : (retval_14 <= 127)) (PreH12 : (retval_13 = (lane8 (b_pre) (4)))) (PreH13 : ((-128) <= retval_13)) (PreH14 : (retval_13 <= 127)) (PreH15 : (retval_12 = (lane8 (b_pre) (3)))) (PreH16 : ((-128) <= retval_12)) (PreH17 : (retval_12 <= 127)) (PreH18 : (retval_11 = (lane8 (b_pre) (2)))) (PreH19 : ((-128) <= retval_11)) (PreH20 : (retval_11 <= 127)) (PreH21 : (retval_10 = (lane8 (b_pre) (1)))) (PreH22 : ((-128) <= retval_10)) (PreH23 : (retval_10 <= 127)) (PreH24 : (retval_9 = (lane8 (b_pre) (0)))) (PreH25 : ((-128) <= retval_9)) (PreH26 : (retval_9 <= 127)) (PreH27 : (retval_8 = (lane8 (a_pre) (7)))) (PreH28 : ((-128) <= retval_8)) (PreH29 : (retval_8 <= 127)) (PreH30 : (retval_7 = (lane8 (a_pre) (6)))) (PreH31 : ((-128) <= retval_7)) (PreH32 : (retval_7 <= 127)) (PreH33 : (retval_2 = (lane8 (a_pre) (5)))) (PreH34 : ((-128) <= retval_2)) (PreH35 : (retval_2 <= 127)) (PreH36 : (retval = (lane8 (a_pre) (4)))) (PreH37 : ((-128) <= retval)) (PreH38 : (retval <= 127)) (PreH39 : (retval_6 = (lane8 (a_pre) (3)))) (PreH40 : ((-128) <= retval_6)) (PreH41 : (retval_6 <= 127)) (PreH42 : (retval_5 = (lane8 (a_pre) (2)))) (PreH43 : ((-128) <= retval_5)) (PreH44 : (retval_5 <= 127)) (PreH45 : (retval_4 = (lane8 (a_pre) (1)))) (PreH46 : ((-128) <= retval_4)) (PreH47 : (retval_4 <= 127)) (PreH48 : (retval_3 = (lane8 (a_pre) (0)))) (PreH49 : ((-128) <= retval_3)) (PreH50 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_19 := vpmax_s8_partial_solve_wit_19_pure -> vpmax_s8_partial_solve_wit_19_aux.

Definition vpmax_s8_partial_solve_wit_20_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval: Z) (retval_2: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (PreH1 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH2 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH3 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH4 : (retval_16 = (lane8 (b_pre) (7)))) (PreH5 : ((-128) <= retval_16)) (PreH6 : (retval_16 <= 127)) (PreH7 : (retval_15 = (lane8 (b_pre) (6)))) (PreH8 : ((-128) <= retval_15)) (PreH9 : (retval_15 <= 127)) (PreH10 : (retval_14 = (lane8 (b_pre) (5)))) (PreH11 : ((-128) <= retval_14)) (PreH12 : (retval_14 <= 127)) (PreH13 : (retval_13 = (lane8 (b_pre) (4)))) (PreH14 : ((-128) <= retval_13)) (PreH15 : (retval_13 <= 127)) (PreH16 : (retval_12 = (lane8 (b_pre) (3)))) (PreH17 : ((-128) <= retval_12)) (PreH18 : (retval_12 <= 127)) (PreH19 : (retval_11 = (lane8 (b_pre) (2)))) (PreH20 : ((-128) <= retval_11)) (PreH21 : (retval_11 <= 127)) (PreH22 : (retval_10 = (lane8 (b_pre) (1)))) (PreH23 : ((-128) <= retval_10)) (PreH24 : (retval_10 <= 127)) (PreH25 : (retval_9 = (lane8 (b_pre) (0)))) (PreH26 : ((-128) <= retval_9)) (PreH27 : (retval_9 <= 127)) (PreH28 : (retval_2 = (lane8 (a_pre) (7)))) (PreH29 : ((-128) <= retval_2)) (PreH30 : (retval_2 <= 127)) (PreH31 : (retval = (lane8 (a_pre) (6)))) (PreH32 : ((-128) <= retval)) (PreH33 : (retval <= 127)) (PreH34 : (retval_8 = (lane8 (a_pre) (5)))) (PreH35 : ((-128) <= retval_8)) (PreH36 : (retval_8 <= 127)) (PreH37 : (retval_7 = (lane8 (a_pre) (4)))) (PreH38 : ((-128) <= retval_7)) (PreH39 : (retval_7 <= 127)) (PreH40 : (retval_6 = (lane8 (a_pre) (3)))) (PreH41 : ((-128) <= retval_6)) (PreH42 : (retval_6 <= 127)) (PreH43 : (retval_5 = (lane8 (a_pre) (2)))) (PreH44 : ((-128) <= retval_5)) (PreH45 : (retval_5 <= 127)) (PreH46 : (retval_4 = (lane8 (a_pre) (1)))) (PreH47 : ((-128) <= retval_4)) (PreH48 : (retval_4 <= 127)) (PreH49 : (retval_3 = (lane8 (a_pre) (0)))) (PreH50 : ((-128) <= retval_3)) (PreH51 : (retval_3 <= 127)) ,
  ((( &( "p3" ) )) # Char  |->_)
  **  ((( &( "p2" ) )) # Char  |-> retval_19)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_10)
  **  ((( &( "b0" ) )) # Char  |-> retval_9)
  **  ((( &( "a7" ) )) # Char  |-> retval_2)
  **  ((( &( "a6" ) )) # Char  |-> retval)
  **  ((( &( "a5" ) )) # Char  |-> retval_8)
  **  ((( &( "a4" ) )) # Char  |-> retval_7)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_20_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval: Z) (retval_2: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (PreH1 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH2 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH3 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH4 : (retval_16 = (lane8 (b_pre) (7)))) (PreH5 : ((-128) <= retval_16)) (PreH6 : (retval_16 <= 127)) (PreH7 : (retval_15 = (lane8 (b_pre) (6)))) (PreH8 : ((-128) <= retval_15)) (PreH9 : (retval_15 <= 127)) (PreH10 : (retval_14 = (lane8 (b_pre) (5)))) (PreH11 : ((-128) <= retval_14)) (PreH12 : (retval_14 <= 127)) (PreH13 : (retval_13 = (lane8 (b_pre) (4)))) (PreH14 : ((-128) <= retval_13)) (PreH15 : (retval_13 <= 127)) (PreH16 : (retval_12 = (lane8 (b_pre) (3)))) (PreH17 : ((-128) <= retval_12)) (PreH18 : (retval_12 <= 127)) (PreH19 : (retval_11 = (lane8 (b_pre) (2)))) (PreH20 : ((-128) <= retval_11)) (PreH21 : (retval_11 <= 127)) (PreH22 : (retval_10 = (lane8 (b_pre) (1)))) (PreH23 : ((-128) <= retval_10)) (PreH24 : (retval_10 <= 127)) (PreH25 : (retval_9 = (lane8 (b_pre) (0)))) (PreH26 : ((-128) <= retval_9)) (PreH27 : (retval_9 <= 127)) (PreH28 : (retval_2 = (lane8 (a_pre) (7)))) (PreH29 : ((-128) <= retval_2)) (PreH30 : (retval_2 <= 127)) (PreH31 : (retval = (lane8 (a_pre) (6)))) (PreH32 : ((-128) <= retval)) (PreH33 : (retval <= 127)) (PreH34 : (retval_8 = (lane8 (a_pre) (5)))) (PreH35 : ((-128) <= retval_8)) (PreH36 : (retval_8 <= 127)) (PreH37 : (retval_7 = (lane8 (a_pre) (4)))) (PreH38 : ((-128) <= retval_7)) (PreH39 : (retval_7 <= 127)) (PreH40 : (retval_6 = (lane8 (a_pre) (3)))) (PreH41 : ((-128) <= retval_6)) (PreH42 : (retval_6 <= 127)) (PreH43 : (retval_5 = (lane8 (a_pre) (2)))) (PreH44 : ((-128) <= retval_5)) (PreH45 : (retval_5 <= 127)) (PreH46 : (retval_4 = (lane8 (a_pre) (1)))) (PreH47 : ((-128) <= retval_4)) (PreH48 : (retval_4 <= 127)) (PreH49 : (retval_3 = (lane8 (a_pre) (0)))) (PreH50 : ((-128) <= retval_3)) (PreH51 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_19 = (zmax (retval_7) (retval_8))) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_2 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_20 := vpmax_s8_partial_solve_wit_20_pure -> vpmax_s8_partial_solve_wit_20_aux.

Definition vpmax_s8_partial_solve_wit_21_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval: Z) (retval_2: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (PreH1 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH2 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH3 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH4 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH5 : (retval_16 = (lane8 (b_pre) (7)))) (PreH6 : ((-128) <= retval_16)) (PreH7 : (retval_16 <= 127)) (PreH8 : (retval_15 = (lane8 (b_pre) (6)))) (PreH9 : ((-128) <= retval_15)) (PreH10 : (retval_15 <= 127)) (PreH11 : (retval_14 = (lane8 (b_pre) (5)))) (PreH12 : ((-128) <= retval_14)) (PreH13 : (retval_14 <= 127)) (PreH14 : (retval_13 = (lane8 (b_pre) (4)))) (PreH15 : ((-128) <= retval_13)) (PreH16 : (retval_13 <= 127)) (PreH17 : (retval_12 = (lane8 (b_pre) (3)))) (PreH18 : ((-128) <= retval_12)) (PreH19 : (retval_12 <= 127)) (PreH20 : (retval_11 = (lane8 (b_pre) (2)))) (PreH21 : ((-128) <= retval_11)) (PreH22 : (retval_11 <= 127)) (PreH23 : (retval_2 = (lane8 (b_pre) (1)))) (PreH24 : ((-128) <= retval_2)) (PreH25 : (retval_2 <= 127)) (PreH26 : (retval = (lane8 (b_pre) (0)))) (PreH27 : ((-128) <= retval)) (PreH28 : (retval <= 127)) (PreH29 : (retval_10 = (lane8 (a_pre) (7)))) (PreH30 : ((-128) <= retval_10)) (PreH31 : (retval_10 <= 127)) (PreH32 : (retval_9 = (lane8 (a_pre) (6)))) (PreH33 : ((-128) <= retval_9)) (PreH34 : (retval_9 <= 127)) (PreH35 : (retval_8 = (lane8 (a_pre) (5)))) (PreH36 : ((-128) <= retval_8)) (PreH37 : (retval_8 <= 127)) (PreH38 : (retval_7 = (lane8 (a_pre) (4)))) (PreH39 : ((-128) <= retval_7)) (PreH40 : (retval_7 <= 127)) (PreH41 : (retval_6 = (lane8 (a_pre) (3)))) (PreH42 : ((-128) <= retval_6)) (PreH43 : (retval_6 <= 127)) (PreH44 : (retval_5 = (lane8 (a_pre) (2)))) (PreH45 : ((-128) <= retval_5)) (PreH46 : (retval_5 <= 127)) (PreH47 : (retval_4 = (lane8 (a_pre) (1)))) (PreH48 : ((-128) <= retval_4)) (PreH49 : (retval_4 <= 127)) (PreH50 : (retval_3 = (lane8 (a_pre) (0)))) (PreH51 : ((-128) <= retval_3)) (PreH52 : (retval_3 <= 127)) ,
  ((( &( "p4" ) )) # Char  |->_)
  **  ((( &( "p3" ) )) # Char  |-> retval_20)
  **  ((( &( "p2" ) )) # Char  |-> retval_19)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_12)
  **  ((( &( "b2" ) )) # Char  |-> retval_11)
  **  ((( &( "b1" ) )) # Char  |-> retval_2)
  **  ((( &( "b0" ) )) # Char  |-> retval)
  **  ((( &( "a7" ) )) # Char  |-> retval_10)
  **  ((( &( "a6" ) )) # Char  |-> retval_9)
  **  ((( &( "a5" ) )) # Char  |-> retval_8)
  **  ((( &( "a4" ) )) # Char  |-> retval_7)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_21_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval: Z) (retval_2: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (PreH1 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH2 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH3 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH4 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH5 : (retval_16 = (lane8 (b_pre) (7)))) (PreH6 : ((-128) <= retval_16)) (PreH7 : (retval_16 <= 127)) (PreH8 : (retval_15 = (lane8 (b_pre) (6)))) (PreH9 : ((-128) <= retval_15)) (PreH10 : (retval_15 <= 127)) (PreH11 : (retval_14 = (lane8 (b_pre) (5)))) (PreH12 : ((-128) <= retval_14)) (PreH13 : (retval_14 <= 127)) (PreH14 : (retval_13 = (lane8 (b_pre) (4)))) (PreH15 : ((-128) <= retval_13)) (PreH16 : (retval_13 <= 127)) (PreH17 : (retval_12 = (lane8 (b_pre) (3)))) (PreH18 : ((-128) <= retval_12)) (PreH19 : (retval_12 <= 127)) (PreH20 : (retval_11 = (lane8 (b_pre) (2)))) (PreH21 : ((-128) <= retval_11)) (PreH22 : (retval_11 <= 127)) (PreH23 : (retval_2 = (lane8 (b_pre) (1)))) (PreH24 : ((-128) <= retval_2)) (PreH25 : (retval_2 <= 127)) (PreH26 : (retval = (lane8 (b_pre) (0)))) (PreH27 : ((-128) <= retval)) (PreH28 : (retval <= 127)) (PreH29 : (retval_10 = (lane8 (a_pre) (7)))) (PreH30 : ((-128) <= retval_10)) (PreH31 : (retval_10 <= 127)) (PreH32 : (retval_9 = (lane8 (a_pre) (6)))) (PreH33 : ((-128) <= retval_9)) (PreH34 : (retval_9 <= 127)) (PreH35 : (retval_8 = (lane8 (a_pre) (5)))) (PreH36 : ((-128) <= retval_8)) (PreH37 : (retval_8 <= 127)) (PreH38 : (retval_7 = (lane8 (a_pre) (4)))) (PreH39 : ((-128) <= retval_7)) (PreH40 : (retval_7 <= 127)) (PreH41 : (retval_6 = (lane8 (a_pre) (3)))) (PreH42 : ((-128) <= retval_6)) (PreH43 : (retval_6 <= 127)) (PreH44 : (retval_5 = (lane8 (a_pre) (2)))) (PreH45 : ((-128) <= retval_5)) (PreH46 : (retval_5 <= 127)) (PreH47 : (retval_4 = (lane8 (a_pre) (1)))) (PreH48 : ((-128) <= retval_4)) (PreH49 : (retval_4 <= 127)) (PreH50 : (retval_3 = (lane8 (a_pre) (0)))) (PreH51 : ((-128) <= retval_3)) (PreH52 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_20 = (zmax (retval_9) (retval_10))) ” 
  &&  “ (retval_19 = (zmax (retval_7) (retval_8))) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_2 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_10 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_21 := vpmax_s8_partial_solve_wit_21_pure -> vpmax_s8_partial_solve_wit_21_aux.

Definition vpmax_s8_partial_solve_wit_22_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval: Z) (retval_2: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (PreH1 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH2 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH3 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH4 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH5 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH6 : (retval_16 = (lane8 (b_pre) (7)))) (PreH7 : ((-128) <= retval_16)) (PreH8 : (retval_16 <= 127)) (PreH9 : (retval_15 = (lane8 (b_pre) (6)))) (PreH10 : ((-128) <= retval_15)) (PreH11 : (retval_15 <= 127)) (PreH12 : (retval_14 = (lane8 (b_pre) (5)))) (PreH13 : ((-128) <= retval_14)) (PreH14 : (retval_14 <= 127)) (PreH15 : (retval_13 = (lane8 (b_pre) (4)))) (PreH16 : ((-128) <= retval_13)) (PreH17 : (retval_13 <= 127)) (PreH18 : (retval_2 = (lane8 (b_pre) (3)))) (PreH19 : ((-128) <= retval_2)) (PreH20 : (retval_2 <= 127)) (PreH21 : (retval = (lane8 (b_pre) (2)))) (PreH22 : ((-128) <= retval)) (PreH23 : (retval <= 127)) (PreH24 : (retval_12 = (lane8 (b_pre) (1)))) (PreH25 : ((-128) <= retval_12)) (PreH26 : (retval_12 <= 127)) (PreH27 : (retval_11 = (lane8 (b_pre) (0)))) (PreH28 : ((-128) <= retval_11)) (PreH29 : (retval_11 <= 127)) (PreH30 : (retval_10 = (lane8 (a_pre) (7)))) (PreH31 : ((-128) <= retval_10)) (PreH32 : (retval_10 <= 127)) (PreH33 : (retval_9 = (lane8 (a_pre) (6)))) (PreH34 : ((-128) <= retval_9)) (PreH35 : (retval_9 <= 127)) (PreH36 : (retval_8 = (lane8 (a_pre) (5)))) (PreH37 : ((-128) <= retval_8)) (PreH38 : (retval_8 <= 127)) (PreH39 : (retval_7 = (lane8 (a_pre) (4)))) (PreH40 : ((-128) <= retval_7)) (PreH41 : (retval_7 <= 127)) (PreH42 : (retval_6 = (lane8 (a_pre) (3)))) (PreH43 : ((-128) <= retval_6)) (PreH44 : (retval_6 <= 127)) (PreH45 : (retval_5 = (lane8 (a_pre) (2)))) (PreH46 : ((-128) <= retval_5)) (PreH47 : (retval_5 <= 127)) (PreH48 : (retval_4 = (lane8 (a_pre) (1)))) (PreH49 : ((-128) <= retval_4)) (PreH50 : (retval_4 <= 127)) (PreH51 : (retval_3 = (lane8 (a_pre) (0)))) (PreH52 : ((-128) <= retval_3)) (PreH53 : (retval_3 <= 127)) ,
  ((( &( "p5" ) )) # Char  |->_)
  **  ((( &( "p4" ) )) # Char  |-> retval_21)
  **  ((( &( "p3" ) )) # Char  |-> retval_20)
  **  ((( &( "p2" ) )) # Char  |-> retval_19)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_14)
  **  ((( &( "b4" ) )) # Char  |-> retval_13)
  **  ((( &( "b3" ) )) # Char  |-> retval_2)
  **  ((( &( "b2" ) )) # Char  |-> retval)
  **  ((( &( "b1" ) )) # Char  |-> retval_12)
  **  ((( &( "b0" ) )) # Char  |-> retval_11)
  **  ((( &( "a7" ) )) # Char  |-> retval_10)
  **  ((( &( "a6" ) )) # Char  |-> retval_9)
  **  ((( &( "a5" ) )) # Char  |-> retval_8)
  **  ((( &( "a4" ) )) # Char  |-> retval_7)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_22_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval: Z) (retval_2: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (PreH1 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH2 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH3 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH4 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH5 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH6 : (retval_16 = (lane8 (b_pre) (7)))) (PreH7 : ((-128) <= retval_16)) (PreH8 : (retval_16 <= 127)) (PreH9 : (retval_15 = (lane8 (b_pre) (6)))) (PreH10 : ((-128) <= retval_15)) (PreH11 : (retval_15 <= 127)) (PreH12 : (retval_14 = (lane8 (b_pre) (5)))) (PreH13 : ((-128) <= retval_14)) (PreH14 : (retval_14 <= 127)) (PreH15 : (retval_13 = (lane8 (b_pre) (4)))) (PreH16 : ((-128) <= retval_13)) (PreH17 : (retval_13 <= 127)) (PreH18 : (retval_2 = (lane8 (b_pre) (3)))) (PreH19 : ((-128) <= retval_2)) (PreH20 : (retval_2 <= 127)) (PreH21 : (retval = (lane8 (b_pre) (2)))) (PreH22 : ((-128) <= retval)) (PreH23 : (retval <= 127)) (PreH24 : (retval_12 = (lane8 (b_pre) (1)))) (PreH25 : ((-128) <= retval_12)) (PreH26 : (retval_12 <= 127)) (PreH27 : (retval_11 = (lane8 (b_pre) (0)))) (PreH28 : ((-128) <= retval_11)) (PreH29 : (retval_11 <= 127)) (PreH30 : (retval_10 = (lane8 (a_pre) (7)))) (PreH31 : ((-128) <= retval_10)) (PreH32 : (retval_10 <= 127)) (PreH33 : (retval_9 = (lane8 (a_pre) (6)))) (PreH34 : ((-128) <= retval_9)) (PreH35 : (retval_9 <= 127)) (PreH36 : (retval_8 = (lane8 (a_pre) (5)))) (PreH37 : ((-128) <= retval_8)) (PreH38 : (retval_8 <= 127)) (PreH39 : (retval_7 = (lane8 (a_pre) (4)))) (PreH40 : ((-128) <= retval_7)) (PreH41 : (retval_7 <= 127)) (PreH42 : (retval_6 = (lane8 (a_pre) (3)))) (PreH43 : ((-128) <= retval_6)) (PreH44 : (retval_6 <= 127)) (PreH45 : (retval_5 = (lane8 (a_pre) (2)))) (PreH46 : ((-128) <= retval_5)) (PreH47 : (retval_5 <= 127)) (PreH48 : (retval_4 = (lane8 (a_pre) (1)))) (PreH49 : ((-128) <= retval_4)) (PreH50 : (retval_4 <= 127)) (PreH51 : (retval_3 = (lane8 (a_pre) (0)))) (PreH52 : ((-128) <= retval_3)) (PreH53 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_21 = (zmax (retval_11) (retval_12))) ” 
  &&  “ (retval_20 = (zmax (retval_9) (retval_10))) ” 
  &&  “ (retval_19 = (zmax (retval_7) (retval_8))) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_2 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_22 := vpmax_s8_partial_solve_wit_22_pure -> vpmax_s8_partial_solve_wit_22_aux.

Definition vpmax_s8_partial_solve_wit_23_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval: Z) (retval_2: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (PreH1 : (retval_22 = (zmax (retval_13) (retval_14)))) (PreH2 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH3 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH4 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH5 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH6 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH7 : (retval_16 = (lane8 (b_pre) (7)))) (PreH8 : ((-128) <= retval_16)) (PreH9 : (retval_16 <= 127)) (PreH10 : (retval_15 = (lane8 (b_pre) (6)))) (PreH11 : ((-128) <= retval_15)) (PreH12 : (retval_15 <= 127)) (PreH13 : (retval_2 = (lane8 (b_pre) (5)))) (PreH14 : ((-128) <= retval_2)) (PreH15 : (retval_2 <= 127)) (PreH16 : (retval = (lane8 (b_pre) (4)))) (PreH17 : ((-128) <= retval)) (PreH18 : (retval <= 127)) (PreH19 : (retval_14 = (lane8 (b_pre) (3)))) (PreH20 : ((-128) <= retval_14)) (PreH21 : (retval_14 <= 127)) (PreH22 : (retval_13 = (lane8 (b_pre) (2)))) (PreH23 : ((-128) <= retval_13)) (PreH24 : (retval_13 <= 127)) (PreH25 : (retval_12 = (lane8 (b_pre) (1)))) (PreH26 : ((-128) <= retval_12)) (PreH27 : (retval_12 <= 127)) (PreH28 : (retval_11 = (lane8 (b_pre) (0)))) (PreH29 : ((-128) <= retval_11)) (PreH30 : (retval_11 <= 127)) (PreH31 : (retval_10 = (lane8 (a_pre) (7)))) (PreH32 : ((-128) <= retval_10)) (PreH33 : (retval_10 <= 127)) (PreH34 : (retval_9 = (lane8 (a_pre) (6)))) (PreH35 : ((-128) <= retval_9)) (PreH36 : (retval_9 <= 127)) (PreH37 : (retval_8 = (lane8 (a_pre) (5)))) (PreH38 : ((-128) <= retval_8)) (PreH39 : (retval_8 <= 127)) (PreH40 : (retval_7 = (lane8 (a_pre) (4)))) (PreH41 : ((-128) <= retval_7)) (PreH42 : (retval_7 <= 127)) (PreH43 : (retval_6 = (lane8 (a_pre) (3)))) (PreH44 : ((-128) <= retval_6)) (PreH45 : (retval_6 <= 127)) (PreH46 : (retval_5 = (lane8 (a_pre) (2)))) (PreH47 : ((-128) <= retval_5)) (PreH48 : (retval_5 <= 127)) (PreH49 : (retval_4 = (lane8 (a_pre) (1)))) (PreH50 : ((-128) <= retval_4)) (PreH51 : (retval_4 <= 127)) (PreH52 : (retval_3 = (lane8 (a_pre) (0)))) (PreH53 : ((-128) <= retval_3)) (PreH54 : (retval_3 <= 127)) ,
  ((( &( "p6" ) )) # Char  |->_)
  **  ((( &( "p5" ) )) # Char  |-> retval_22)
  **  ((( &( "p4" ) )) # Char  |-> retval_21)
  **  ((( &( "p3" ) )) # Char  |-> retval_20)
  **  ((( &( "p2" ) )) # Char  |-> retval_19)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_16)
  **  ((( &( "b6" ) )) # Char  |-> retval_15)
  **  ((( &( "b5" ) )) # Char  |-> retval_2)
  **  ((( &( "b4" ) )) # Char  |-> retval)
  **  ((( &( "b3" ) )) # Char  |-> retval_14)
  **  ((( &( "b2" ) )) # Char  |-> retval_13)
  **  ((( &( "b1" ) )) # Char  |-> retval_12)
  **  ((( &( "b0" ) )) # Char  |-> retval_11)
  **  ((( &( "a7" ) )) # Char  |-> retval_10)
  **  ((( &( "a6" ) )) # Char  |-> retval_9)
  **  ((( &( "a5" ) )) # Char  |-> retval_8)
  **  ((( &( "a4" ) )) # Char  |-> retval_7)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_23_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval: Z) (retval_2: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (PreH1 : (retval_22 = (zmax (retval_13) (retval_14)))) (PreH2 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH3 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH4 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH5 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH6 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH7 : (retval_16 = (lane8 (b_pre) (7)))) (PreH8 : ((-128) <= retval_16)) (PreH9 : (retval_16 <= 127)) (PreH10 : (retval_15 = (lane8 (b_pre) (6)))) (PreH11 : ((-128) <= retval_15)) (PreH12 : (retval_15 <= 127)) (PreH13 : (retval_2 = (lane8 (b_pre) (5)))) (PreH14 : ((-128) <= retval_2)) (PreH15 : (retval_2 <= 127)) (PreH16 : (retval = (lane8 (b_pre) (4)))) (PreH17 : ((-128) <= retval)) (PreH18 : (retval <= 127)) (PreH19 : (retval_14 = (lane8 (b_pre) (3)))) (PreH20 : ((-128) <= retval_14)) (PreH21 : (retval_14 <= 127)) (PreH22 : (retval_13 = (lane8 (b_pre) (2)))) (PreH23 : ((-128) <= retval_13)) (PreH24 : (retval_13 <= 127)) (PreH25 : (retval_12 = (lane8 (b_pre) (1)))) (PreH26 : ((-128) <= retval_12)) (PreH27 : (retval_12 <= 127)) (PreH28 : (retval_11 = (lane8 (b_pre) (0)))) (PreH29 : ((-128) <= retval_11)) (PreH30 : (retval_11 <= 127)) (PreH31 : (retval_10 = (lane8 (a_pre) (7)))) (PreH32 : ((-128) <= retval_10)) (PreH33 : (retval_10 <= 127)) (PreH34 : (retval_9 = (lane8 (a_pre) (6)))) (PreH35 : ((-128) <= retval_9)) (PreH36 : (retval_9 <= 127)) (PreH37 : (retval_8 = (lane8 (a_pre) (5)))) (PreH38 : ((-128) <= retval_8)) (PreH39 : (retval_8 <= 127)) (PreH40 : (retval_7 = (lane8 (a_pre) (4)))) (PreH41 : ((-128) <= retval_7)) (PreH42 : (retval_7 <= 127)) (PreH43 : (retval_6 = (lane8 (a_pre) (3)))) (PreH44 : ((-128) <= retval_6)) (PreH45 : (retval_6 <= 127)) (PreH46 : (retval_5 = (lane8 (a_pre) (2)))) (PreH47 : ((-128) <= retval_5)) (PreH48 : (retval_5 <= 127)) (PreH49 : (retval_4 = (lane8 (a_pre) (1)))) (PreH50 : ((-128) <= retval_4)) (PreH51 : (retval_4 <= 127)) (PreH52 : (retval_3 = (lane8 (a_pre) (0)))) (PreH53 : ((-128) <= retval_3)) (PreH54 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_22 = (zmax (retval_13) (retval_14))) ” 
  &&  “ (retval_21 = (zmax (retval_11) (retval_12))) ” 
  &&  “ (retval_20 = (zmax (retval_9) (retval_10))) ” 
  &&  “ (retval_19 = (zmax (retval_7) (retval_8))) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_2 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_23 := vpmax_s8_partial_solve_wit_23_pure -> vpmax_s8_partial_solve_wit_23_aux.

Definition vpmax_s8_partial_solve_wit_24_pure := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval: Z) (retval_2: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (PreH1 : (retval_23 = (zmax (retval_15) (retval_16)))) (PreH2 : (retval_22 = (zmax (retval_13) (retval_14)))) (PreH3 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH4 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH5 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH6 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH7 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH8 : (retval_2 = (lane8 (b_pre) (7)))) (PreH9 : ((-128) <= retval_2)) (PreH10 : (retval_2 <= 127)) (PreH11 : (retval = (lane8 (b_pre) (6)))) (PreH12 : ((-128) <= retval)) (PreH13 : (retval <= 127)) (PreH14 : (retval_16 = (lane8 (b_pre) (5)))) (PreH15 : ((-128) <= retval_16)) (PreH16 : (retval_16 <= 127)) (PreH17 : (retval_15 = (lane8 (b_pre) (4)))) (PreH18 : ((-128) <= retval_15)) (PreH19 : (retval_15 <= 127)) (PreH20 : (retval_14 = (lane8 (b_pre) (3)))) (PreH21 : ((-128) <= retval_14)) (PreH22 : (retval_14 <= 127)) (PreH23 : (retval_13 = (lane8 (b_pre) (2)))) (PreH24 : ((-128) <= retval_13)) (PreH25 : (retval_13 <= 127)) (PreH26 : (retval_12 = (lane8 (b_pre) (1)))) (PreH27 : ((-128) <= retval_12)) (PreH28 : (retval_12 <= 127)) (PreH29 : (retval_11 = (lane8 (b_pre) (0)))) (PreH30 : ((-128) <= retval_11)) (PreH31 : (retval_11 <= 127)) (PreH32 : (retval_10 = (lane8 (a_pre) (7)))) (PreH33 : ((-128) <= retval_10)) (PreH34 : (retval_10 <= 127)) (PreH35 : (retval_9 = (lane8 (a_pre) (6)))) (PreH36 : ((-128) <= retval_9)) (PreH37 : (retval_9 <= 127)) (PreH38 : (retval_8 = (lane8 (a_pre) (5)))) (PreH39 : ((-128) <= retval_8)) (PreH40 : (retval_8 <= 127)) (PreH41 : (retval_7 = (lane8 (a_pre) (4)))) (PreH42 : ((-128) <= retval_7)) (PreH43 : (retval_7 <= 127)) (PreH44 : (retval_6 = (lane8 (a_pre) (3)))) (PreH45 : ((-128) <= retval_6)) (PreH46 : (retval_6 <= 127)) (PreH47 : (retval_5 = (lane8 (a_pre) (2)))) (PreH48 : ((-128) <= retval_5)) (PreH49 : (retval_5 <= 127)) (PreH50 : (retval_4 = (lane8 (a_pre) (1)))) (PreH51 : ((-128) <= retval_4)) (PreH52 : (retval_4 <= 127)) (PreH53 : (retval_3 = (lane8 (a_pre) (0)))) (PreH54 : ((-128) <= retval_3)) (PreH55 : (retval_3 <= 127)) ,
  ((( &( "p7" ) )) # Char  |->_)
  **  ((( &( "p6" ) )) # Char  |-> retval_23)
  **  ((( &( "p5" ) )) # Char  |-> retval_22)
  **  ((( &( "p4" ) )) # Char  |-> retval_21)
  **  ((( &( "p3" ) )) # Char  |-> retval_20)
  **  ((( &( "p2" ) )) # Char  |-> retval_19)
  **  ((( &( "p1" ) )) # Char  |-> retval_18)
  **  ((( &( "p0" ) )) # Char  |-> retval_17)
  **  ((( &( "b7" ) )) # Char  |-> retval_2)
  **  ((( &( "b6" ) )) # Char  |-> retval)
  **  ((( &( "b5" ) )) # Char  |-> retval_16)
  **  ((( &( "b4" ) )) # Char  |-> retval_15)
  **  ((( &( "b3" ) )) # Char  |-> retval_14)
  **  ((( &( "b2" ) )) # Char  |-> retval_13)
  **  ((( &( "b1" ) )) # Char  |-> retval_12)
  **  ((( &( "b0" ) )) # Char  |-> retval_11)
  **  ((( &( "a7" ) )) # Char  |-> retval_10)
  **  ((( &( "a6" ) )) # Char  |-> retval_9)
  **  ((( &( "a5" ) )) # Char  |-> retval_8)
  **  ((( &( "a4" ) )) # Char  |-> retval_7)
  **  ((( &( "a3" ) )) # Char  |-> retval_6)
  **  ((( &( "a2" ) )) # Char  |-> retval_5)
  **  ((( &( "a1" ) )) # Char  |-> retval_4)
  **  ((( &( "a0" ) )) # Char  |-> retval_3)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_24_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval: Z) (retval_2: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (PreH1 : (retval_23 = (zmax (retval_15) (retval_16)))) (PreH2 : (retval_22 = (zmax (retval_13) (retval_14)))) (PreH3 : (retval_21 = (zmax (retval_11) (retval_12)))) (PreH4 : (retval_20 = (zmax (retval_9) (retval_10)))) (PreH5 : (retval_19 = (zmax (retval_7) (retval_8)))) (PreH6 : (retval_18 = (zmax (retval_5) (retval_6)))) (PreH7 : (retval_17 = (zmax (retval_3) (retval_4)))) (PreH8 : (retval_2 = (lane8 (b_pre) (7)))) (PreH9 : ((-128) <= retval_2)) (PreH10 : (retval_2 <= 127)) (PreH11 : (retval = (lane8 (b_pre) (6)))) (PreH12 : ((-128) <= retval)) (PreH13 : (retval <= 127)) (PreH14 : (retval_16 = (lane8 (b_pre) (5)))) (PreH15 : ((-128) <= retval_16)) (PreH16 : (retval_16 <= 127)) (PreH17 : (retval_15 = (lane8 (b_pre) (4)))) (PreH18 : ((-128) <= retval_15)) (PreH19 : (retval_15 <= 127)) (PreH20 : (retval_14 = (lane8 (b_pre) (3)))) (PreH21 : ((-128) <= retval_14)) (PreH22 : (retval_14 <= 127)) (PreH23 : (retval_13 = (lane8 (b_pre) (2)))) (PreH24 : ((-128) <= retval_13)) (PreH25 : (retval_13 <= 127)) (PreH26 : (retval_12 = (lane8 (b_pre) (1)))) (PreH27 : ((-128) <= retval_12)) (PreH28 : (retval_12 <= 127)) (PreH29 : (retval_11 = (lane8 (b_pre) (0)))) (PreH30 : ((-128) <= retval_11)) (PreH31 : (retval_11 <= 127)) (PreH32 : (retval_10 = (lane8 (a_pre) (7)))) (PreH33 : ((-128) <= retval_10)) (PreH34 : (retval_10 <= 127)) (PreH35 : (retval_9 = (lane8 (a_pre) (6)))) (PreH36 : ((-128) <= retval_9)) (PreH37 : (retval_9 <= 127)) (PreH38 : (retval_8 = (lane8 (a_pre) (5)))) (PreH39 : ((-128) <= retval_8)) (PreH40 : (retval_8 <= 127)) (PreH41 : (retval_7 = (lane8 (a_pre) (4)))) (PreH42 : ((-128) <= retval_7)) (PreH43 : (retval_7 <= 127)) (PreH44 : (retval_6 = (lane8 (a_pre) (3)))) (PreH45 : ((-128) <= retval_6)) (PreH46 : (retval_6 <= 127)) (PreH47 : (retval_5 = (lane8 (a_pre) (2)))) (PreH48 : ((-128) <= retval_5)) (PreH49 : (retval_5 <= 127)) (PreH50 : (retval_4 = (lane8 (a_pre) (1)))) (PreH51 : ((-128) <= retval_4)) (PreH52 : (retval_4 <= 127)) (PreH53 : (retval_3 = (lane8 (a_pre) (0)))) (PreH54 : ((-128) <= retval_3)) (PreH55 : (retval_3 <= 127)) ,
  TT && emp 
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval_23 = (zmax (retval_15) (retval_16))) ” 
  &&  “ (retval_22 = (zmax (retval_13) (retval_14))) ” 
  &&  “ (retval_21 = (zmax (retval_11) (retval_12))) ” 
  &&  “ (retval_20 = (zmax (retval_9) (retval_10))) ” 
  &&  “ (retval_19 = (zmax (retval_7) (retval_8))) ” 
  &&  “ (retval_18 = (zmax (retval_5) (retval_6))) ” 
  &&  “ (retval_17 = (zmax (retval_3) (retval_4))) ” 
  &&  “ (retval_2 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ (retval = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ (retval_16 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ” 
  &&  “ (retval_8 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ” 
  &&  “ (retval_7 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ (retval_6 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ (retval_5 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ (retval_4 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ (retval_3 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_24 := vpmax_s8_partial_solve_wit_24_pure -> vpmax_s8_partial_solve_wit_24_aux.

Definition vpmax_s8_partial_solve_wit_25_pure := 
(
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH2 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH3 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH4 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH5 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH6 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH7 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH8 : (retval = (zmax (retval_9) (retval_10)))) (PreH9 : (retval_24 = (lane8 (b_pre) (7)))) (PreH10 : ((-128) <= retval_24)) (PreH11 : (retval_24 <= 127)) (PreH12 : (retval_23 = (lane8 (b_pre) (6)))) (PreH13 : ((-128) <= retval_23)) (PreH14 : (retval_23 <= 127)) (PreH15 : (retval_22 = (lane8 (b_pre) (5)))) (PreH16 : ((-128) <= retval_22)) (PreH17 : (retval_22 <= 127)) (PreH18 : (retval_21 = (lane8 (b_pre) (4)))) (PreH19 : ((-128) <= retval_21)) (PreH20 : (retval_21 <= 127)) (PreH21 : (retval_20 = (lane8 (b_pre) (3)))) (PreH22 : ((-128) <= retval_20)) (PreH23 : (retval_20 <= 127)) (PreH24 : (retval_19 = (lane8 (b_pre) (2)))) (PreH25 : ((-128) <= retval_19)) (PreH26 : (retval_19 <= 127)) (PreH27 : (retval_18 = (lane8 (b_pre) (1)))) (PreH28 : ((-128) <= retval_18)) (PreH29 : (retval_18 <= 127)) (PreH30 : (retval_17 = (lane8 (b_pre) (0)))) (PreH31 : ((-128) <= retval_17)) (PreH32 : (retval_17 <= 127)) (PreH33 : (retval_16 = (lane8 (a_pre) (7)))) (PreH34 : ((-128) <= retval_16)) (PreH35 : (retval_16 <= 127)) (PreH36 : (retval_15 = (lane8 (a_pre) (6)))) (PreH37 : ((-128) <= retval_15)) (PreH38 : (retval_15 <= 127)) (PreH39 : (retval_14 = (lane8 (a_pre) (5)))) (PreH40 : ((-128) <= retval_14)) (PreH41 : (retval_14 <= 127)) (PreH42 : (retval_13 = (lane8 (a_pre) (4)))) (PreH43 : ((-128) <= retval_13)) (PreH44 : (retval_13 <= 127)) (PreH45 : (retval_12 = (lane8 (a_pre) (3)))) (PreH46 : ((-128) <= retval_12)) (PreH47 : (retval_12 <= 127)) (PreH48 : (retval_11 = (lane8 (a_pre) (2)))) (PreH49 : ((-128) <= retval_11)) (PreH50 : (retval_11 <= 127)) (PreH51 : (retval_10 = (lane8 (a_pre) (1)))) (PreH52 : ((-128) <= retval_10)) (PreH53 : (retval_10 <= 127)) (PreH54 : (retval_9 = (lane8 (a_pre) (0)))) (PreH55 : ((-128) <= retval_9)) (PreH56 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_8 <= 127) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval) ”
) \/
(
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_8 <= 127) ”
).

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_1 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_2 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_3 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_2) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_4 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_2 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_5 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_3) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_6 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_3 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_7 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_4) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_8 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_4 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_9 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_5) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_10 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_5 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_11 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_6) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_12 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_6 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_13 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_7) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_14 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_7 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_15 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ ((-128) <= retval_8) ”
.

Definition vpmax_s8_partial_solve_wit_25_pure_split_goal_16 := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (b_pre <= UINT64_MAX)) (PreH2 : (a_pre <= UINT64_MAX)) (PreH3 : (b_pre >= 0)) (PreH4 : (a_pre >= 0)) (PreH5 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH6 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH7 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH8 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH9 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH10 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH11 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH12 : (retval = (zmax (retval_9) (retval_10)))) (PreH13 : (retval_24 = (lane8 (b_pre) (7)))) (PreH14 : ((-128) <= retval_24)) (PreH15 : (retval_24 <= 127)) (PreH16 : (retval_23 = (lane8 (b_pre) (6)))) (PreH17 : ((-128) <= retval_23)) (PreH18 : (retval_23 <= 127)) (PreH19 : (retval_22 = (lane8 (b_pre) (5)))) (PreH20 : ((-128) <= retval_22)) (PreH21 : (retval_22 <= 127)) (PreH22 : (retval_21 = (lane8 (b_pre) (4)))) (PreH23 : ((-128) <= retval_21)) (PreH24 : (retval_21 <= 127)) (PreH25 : (retval_20 = (lane8 (b_pre) (3)))) (PreH26 : ((-128) <= retval_20)) (PreH27 : (retval_20 <= 127)) (PreH28 : (retval_19 = (lane8 (b_pre) (2)))) (PreH29 : ((-128) <= retval_19)) (PreH30 : (retval_19 <= 127)) (PreH31 : (retval_18 = (lane8 (b_pre) (1)))) (PreH32 : ((-128) <= retval_18)) (PreH33 : (retval_18 <= 127)) (PreH34 : (retval_17 = (lane8 (b_pre) (0)))) (PreH35 : ((-128) <= retval_17)) (PreH36 : (retval_17 <= 127)) (PreH37 : (retval_16 = (lane8 (a_pre) (7)))) (PreH38 : ((-128) <= retval_16)) (PreH39 : (retval_16 <= 127)) (PreH40 : (retval_15 = (lane8 (a_pre) (6)))) (PreH41 : ((-128) <= retval_15)) (PreH42 : (retval_15 <= 127)) (PreH43 : (retval_14 = (lane8 (a_pre) (5)))) (PreH44 : ((-128) <= retval_14)) (PreH45 : (retval_14 <= 127)) (PreH46 : (retval_13 = (lane8 (a_pre) (4)))) (PreH47 : ((-128) <= retval_13)) (PreH48 : (retval_13 <= 127)) (PreH49 : (retval_12 = (lane8 (a_pre) (3)))) (PreH50 : ((-128) <= retval_12)) (PreH51 : (retval_12 <= 127)) (PreH52 : (retval_11 = (lane8 (a_pre) (2)))) (PreH53 : ((-128) <= retval_11)) (PreH54 : (retval_11 <= 127)) (PreH55 : (retval_10 = (lane8 (a_pre) (1)))) (PreH56 : ((-128) <= retval_10)) (PreH57 : (retval_10 <= 127)) (PreH58 : (retval_9 = (lane8 (a_pre) (0)))) (PreH59 : ((-128) <= retval_9)) (PreH60 : (retval_9 <= 127)) ,
  ((( &( "p7" ) )) # Char  |-> retval_8)
  **  ((( &( "p6" ) )) # Char  |-> retval_7)
  **  ((( &( "p5" ) )) # Char  |-> retval_6)
  **  ((( &( "p4" ) )) # Char  |-> retval_5)
  **  ((( &( "p3" ) )) # Char  |-> retval_4)
  **  ((( &( "p2" ) )) # Char  |-> retval_3)
  **  ((( &( "p1" ) )) # Char  |-> retval_2)
  **  ((( &( "p0" ) )) # Char  |-> retval)
  **  ((( &( "b7" ) )) # Char  |-> retval_24)
  **  ((( &( "b6" ) )) # Char  |-> retval_23)
  **  ((( &( "b5" ) )) # Char  |-> retval_22)
  **  ((( &( "b4" ) )) # Char  |-> retval_21)
  **  ((( &( "b3" ) )) # Char  |-> retval_20)
  **  ((( &( "b2" ) )) # Char  |-> retval_19)
  **  ((( &( "b1" ) )) # Char  |-> retval_18)
  **  ((( &( "b0" ) )) # Char  |-> retval_17)
  **  ((( &( "a7" ) )) # Char  |-> retval_16)
  **  ((( &( "a6" ) )) # Char  |-> retval_15)
  **  ((( &( "a5" ) )) # Char  |-> retval_14)
  **  ((( &( "a4" ) )) # Char  |-> retval_13)
  **  ((( &( "a3" ) )) # Char  |-> retval_12)
  **  ((( &( "a2" ) )) # Char  |-> retval_11)
  **  ((( &( "a1" ) )) # Char  |-> retval_10)
  **  ((( &( "a0" ) )) # Char  |-> retval_9)
  **  ((( &( "a" ) )) # UInt64  |-> a_pre)
  **  ((( &( "b" ) )) # UInt64  |-> b_pre)
|--
  “ (retval_8 <= 127) ”
.

Definition vpmax_s8_partial_solve_wit_25_aux := 
forall (b_pre: Z) (a_pre: Z) (retval_9: Z) (retval_10: Z) (retval_11: Z) (retval_12: Z) (retval_13: Z) (retval_14: Z) (retval_15: Z) (retval_16: Z) (retval_17: Z) (retval_18: Z) (retval_19: Z) (retval_20: Z) (retval_21: Z) (retval_22: Z) (retval_23: Z) (retval_24: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z) (retval_7: Z) (retval_8: Z) (PreH1 : (retval_8 = (zmax (retval_23) (retval_24)))) (PreH2 : (retval_7 = (zmax (retval_21) (retval_22)))) (PreH3 : (retval_6 = (zmax (retval_19) (retval_20)))) (PreH4 : (retval_5 = (zmax (retval_17) (retval_18)))) (PreH5 : (retval_4 = (zmax (retval_15) (retval_16)))) (PreH6 : (retval_3 = (zmax (retval_13) (retval_14)))) (PreH7 : (retval_2 = (zmax (retval_11) (retval_12)))) (PreH8 : (retval = (zmax (retval_9) (retval_10)))) (PreH9 : (retval_24 = (lane8 (b_pre) (7)))) (PreH10 : ((-128) <= retval_24)) (PreH11 : (retval_24 <= 127)) (PreH12 : (retval_23 = (lane8 (b_pre) (6)))) (PreH13 : ((-128) <= retval_23)) (PreH14 : (retval_23 <= 127)) (PreH15 : (retval_22 = (lane8 (b_pre) (5)))) (PreH16 : ((-128) <= retval_22)) (PreH17 : (retval_22 <= 127)) (PreH18 : (retval_21 = (lane8 (b_pre) (4)))) (PreH19 : ((-128) <= retval_21)) (PreH20 : (retval_21 <= 127)) (PreH21 : (retval_20 = (lane8 (b_pre) (3)))) (PreH22 : ((-128) <= retval_20)) (PreH23 : (retval_20 <= 127)) (PreH24 : (retval_19 = (lane8 (b_pre) (2)))) (PreH25 : ((-128) <= retval_19)) (PreH26 : (retval_19 <= 127)) (PreH27 : (retval_18 = (lane8 (b_pre) (1)))) (PreH28 : ((-128) <= retval_18)) (PreH29 : (retval_18 <= 127)) (PreH30 : (retval_17 = (lane8 (b_pre) (0)))) (PreH31 : ((-128) <= retval_17)) (PreH32 : (retval_17 <= 127)) (PreH33 : (retval_16 = (lane8 (a_pre) (7)))) (PreH34 : ((-128) <= retval_16)) (PreH35 : (retval_16 <= 127)) (PreH36 : (retval_15 = (lane8 (a_pre) (6)))) (PreH37 : ((-128) <= retval_15)) (PreH38 : (retval_15 <= 127)) (PreH39 : (retval_14 = (lane8 (a_pre) (5)))) (PreH40 : ((-128) <= retval_14)) (PreH41 : (retval_14 <= 127)) (PreH42 : (retval_13 = (lane8 (a_pre) (4)))) (PreH43 : ((-128) <= retval_13)) (PreH44 : (retval_13 <= 127)) (PreH45 : (retval_12 = (lane8 (a_pre) (3)))) (PreH46 : ((-128) <= retval_12)) (PreH47 : (retval_12 <= 127)) (PreH48 : (retval_11 = (lane8 (a_pre) (2)))) (PreH49 : ((-128) <= retval_11)) (PreH50 : (retval_11 <= 127)) (PreH51 : (retval_10 = (lane8 (a_pre) (1)))) (PreH52 : ((-128) <= retval_10)) (PreH53 : (retval_10 <= 127)) (PreH54 : (retval_9 = (lane8 (a_pre) (0)))) (PreH55 : ((-128) <= retval_9)) (PreH56 : (retval_9 <= 127)) ,
  TT && emp 
|--
  “ (retval_8 <= 127) ” 
  &&  “ ((-128) <= retval_8) ” 
  &&  “ (retval_7 <= 127) ” 
  &&  “ ((-128) <= retval_7) ” 
  &&  “ (retval_6 <= 127) ” 
  &&  “ ((-128) <= retval_6) ” 
  &&  “ (retval_5 <= 127) ” 
  &&  “ ((-128) <= retval_5) ” 
  &&  “ (retval_4 <= 127) ” 
  &&  “ ((-128) <= retval_4) ” 
  &&  “ (retval_3 <= 127) ” 
  &&  “ ((-128) <= retval_3) ” 
  &&  “ (retval_2 <= 127) ” 
  &&  “ ((-128) <= retval_2) ” 
  &&  “ (retval <= 127) ” 
  &&  “ ((-128) <= retval) ” 
  &&  “ (retval_8 = (zmax (retval_23) (retval_24))) ” 
  &&  “ (retval_7 = (zmax (retval_21) (retval_22))) ” 
  &&  “ (retval_6 = (zmax (retval_19) (retval_20))) ” 
  &&  “ (retval_5 = (zmax (retval_17) (retval_18))) ” 
  &&  “ (retval_4 = (zmax (retval_15) (retval_16))) ” 
  &&  “ (retval_3 = (zmax (retval_13) (retval_14))) ” 
  &&  “ (retval_2 = (zmax (retval_11) (retval_12))) ” 
  &&  “ (retval = (zmax (retval_9) (retval_10))) ” 
  &&  “ (retval_24 = (lane8 (b_pre) (7))) ” 
  &&  “ ((-128) <= retval_24) ” 
  &&  “ (retval_24 <= 127) ” 
  &&  “ (retval_23 = (lane8 (b_pre) (6))) ” 
  &&  “ ((-128) <= retval_23) ” 
  &&  “ (retval_23 <= 127) ” 
  &&  “ (retval_22 = (lane8 (b_pre) (5))) ” 
  &&  “ ((-128) <= retval_22) ” 
  &&  “ (retval_22 <= 127) ” 
  &&  “ (retval_21 = (lane8 (b_pre) (4))) ” 
  &&  “ ((-128) <= retval_21) ” 
  &&  “ (retval_21 <= 127) ” 
  &&  “ (retval_20 = (lane8 (b_pre) (3))) ” 
  &&  “ ((-128) <= retval_20) ” 
  &&  “ (retval_20 <= 127) ” 
  &&  “ (retval_19 = (lane8 (b_pre) (2))) ” 
  &&  “ ((-128) <= retval_19) ” 
  &&  “ (retval_19 <= 127) ” 
  &&  “ (retval_18 = (lane8 (b_pre) (1))) ” 
  &&  “ ((-128) <= retval_18) ” 
  &&  “ (retval_18 <= 127) ” 
  &&  “ (retval_17 = (lane8 (b_pre) (0))) ” 
  &&  “ ((-128) <= retval_17) ” 
  &&  “ (retval_17 <= 127) ” 
  &&  “ (retval_16 = (lane8 (a_pre) (7))) ” 
  &&  “ ((-128) <= retval_16) ” 
  &&  “ (retval_16 <= 127) ” 
  &&  “ (retval_15 = (lane8 (a_pre) (6))) ” 
  &&  “ ((-128) <= retval_15) ” 
  &&  “ (retval_15 <= 127) ” 
  &&  “ (retval_14 = (lane8 (a_pre) (5))) ” 
  &&  “ ((-128) <= retval_14) ” 
  &&  “ (retval_14 <= 127) ” 
  &&  “ (retval_13 = (lane8 (a_pre) (4))) ” 
  &&  “ ((-128) <= retval_13) ” 
  &&  “ (retval_13 <= 127) ” 
  &&  “ (retval_12 = (lane8 (a_pre) (3))) ” 
  &&  “ ((-128) <= retval_12) ” 
  &&  “ (retval_12 <= 127) ” 
  &&  “ (retval_11 = (lane8 (a_pre) (2))) ” 
  &&  “ ((-128) <= retval_11) ” 
  &&  “ (retval_11 <= 127) ” 
  &&  “ (retval_10 = (lane8 (a_pre) (1))) ” 
  &&  “ ((-128) <= retval_10) ” 
  &&  “ (retval_10 <= 127) ” 
  &&  “ (retval_9 = (lane8 (a_pre) (0))) ” 
  &&  “ ((-128) <= retval_9) ” 
  &&  “ (retval_9 <= 127) ”
  &&  emp
.

Definition vpmax_s8_partial_solve_wit_25 := vpmax_s8_partial_solve_wit_25_pure -> vpmax_s8_partial_solve_wit_25_aux.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_vpmax_s8_safety_wit_1 : vpmax_s8_safety_wit_1.
Axiom proof_of_vpmax_s8_safety_wit_2 : vpmax_s8_safety_wit_2.
Axiom proof_of_vpmax_s8_safety_wit_3 : vpmax_s8_safety_wit_3.
Axiom proof_of_vpmax_s8_safety_wit_4 : vpmax_s8_safety_wit_4.
Axiom proof_of_vpmax_s8_safety_wit_5 : vpmax_s8_safety_wit_5.
Axiom proof_of_vpmax_s8_safety_wit_6 : vpmax_s8_safety_wit_6.
Axiom proof_of_vpmax_s8_safety_wit_7 : vpmax_s8_safety_wit_7.
Axiom proof_of_vpmax_s8_safety_wit_8 : vpmax_s8_safety_wit_8.
Axiom proof_of_vpmax_s8_safety_wit_9 : vpmax_s8_safety_wit_9.
Axiom proof_of_vpmax_s8_safety_wit_10 : vpmax_s8_safety_wit_10.
Axiom proof_of_vpmax_s8_safety_wit_11 : vpmax_s8_safety_wit_11.
Axiom proof_of_vpmax_s8_safety_wit_12 : vpmax_s8_safety_wit_12.
Axiom proof_of_vpmax_s8_safety_wit_13 : vpmax_s8_safety_wit_13.
Axiom proof_of_vpmax_s8_safety_wit_14 : vpmax_s8_safety_wit_14.
Axiom proof_of_vpmax_s8_safety_wit_15 : vpmax_s8_safety_wit_15.
Axiom proof_of_vpmax_s8_safety_wit_16 : vpmax_s8_safety_wit_16.
Axiom proof_of_vpmax_s8_return_wit_1 : vpmax_s8_return_wit_1.
Axiom proof_of_vpmax_s8_partial_solve_wit_1_pure : vpmax_s8_partial_solve_wit_1_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_1 : vpmax_s8_partial_solve_wit_1.
Axiom proof_of_vpmax_s8_partial_solve_wit_2_pure : vpmax_s8_partial_solve_wit_2_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_2 : vpmax_s8_partial_solve_wit_2.
Axiom proof_of_vpmax_s8_partial_solve_wit_3_pure : vpmax_s8_partial_solve_wit_3_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_3 : vpmax_s8_partial_solve_wit_3.
Axiom proof_of_vpmax_s8_partial_solve_wit_4_pure : vpmax_s8_partial_solve_wit_4_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_4 : vpmax_s8_partial_solve_wit_4.
Axiom proof_of_vpmax_s8_partial_solve_wit_5_pure : vpmax_s8_partial_solve_wit_5_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_5 : vpmax_s8_partial_solve_wit_5.
Axiom proof_of_vpmax_s8_partial_solve_wit_6_pure : vpmax_s8_partial_solve_wit_6_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_6 : vpmax_s8_partial_solve_wit_6.
Axiom proof_of_vpmax_s8_partial_solve_wit_7_pure : vpmax_s8_partial_solve_wit_7_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_7 : vpmax_s8_partial_solve_wit_7.
Axiom proof_of_vpmax_s8_partial_solve_wit_8_pure : vpmax_s8_partial_solve_wit_8_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_8 : vpmax_s8_partial_solve_wit_8.
Axiom proof_of_vpmax_s8_partial_solve_wit_9_pure : vpmax_s8_partial_solve_wit_9_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_9 : vpmax_s8_partial_solve_wit_9.
Axiom proof_of_vpmax_s8_partial_solve_wit_10_pure : vpmax_s8_partial_solve_wit_10_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_10 : vpmax_s8_partial_solve_wit_10.
Axiom proof_of_vpmax_s8_partial_solve_wit_11_pure : vpmax_s8_partial_solve_wit_11_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_11 : vpmax_s8_partial_solve_wit_11.
Axiom proof_of_vpmax_s8_partial_solve_wit_12_pure : vpmax_s8_partial_solve_wit_12_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_12 : vpmax_s8_partial_solve_wit_12.
Axiom proof_of_vpmax_s8_partial_solve_wit_13_pure : vpmax_s8_partial_solve_wit_13_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_13 : vpmax_s8_partial_solve_wit_13.
Axiom proof_of_vpmax_s8_partial_solve_wit_14_pure : vpmax_s8_partial_solve_wit_14_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_14 : vpmax_s8_partial_solve_wit_14.
Axiom proof_of_vpmax_s8_partial_solve_wit_15_pure : vpmax_s8_partial_solve_wit_15_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_15 : vpmax_s8_partial_solve_wit_15.
Axiom proof_of_vpmax_s8_partial_solve_wit_16_pure : vpmax_s8_partial_solve_wit_16_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_16 : vpmax_s8_partial_solve_wit_16.
Axiom proof_of_vpmax_s8_partial_solve_wit_17_pure : vpmax_s8_partial_solve_wit_17_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_17 : vpmax_s8_partial_solve_wit_17.
Axiom proof_of_vpmax_s8_partial_solve_wit_18_pure : vpmax_s8_partial_solve_wit_18_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_18 : vpmax_s8_partial_solve_wit_18.
Axiom proof_of_vpmax_s8_partial_solve_wit_19_pure : vpmax_s8_partial_solve_wit_19_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_19 : vpmax_s8_partial_solve_wit_19.
Axiom proof_of_vpmax_s8_partial_solve_wit_20_pure : vpmax_s8_partial_solve_wit_20_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_20 : vpmax_s8_partial_solve_wit_20.
Axiom proof_of_vpmax_s8_partial_solve_wit_21_pure : vpmax_s8_partial_solve_wit_21_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_21 : vpmax_s8_partial_solve_wit_21.
Axiom proof_of_vpmax_s8_partial_solve_wit_22_pure : vpmax_s8_partial_solve_wit_22_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_22 : vpmax_s8_partial_solve_wit_22.
Axiom proof_of_vpmax_s8_partial_solve_wit_23_pure : vpmax_s8_partial_solve_wit_23_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_23 : vpmax_s8_partial_solve_wit_23.
Axiom proof_of_vpmax_s8_partial_solve_wit_24_pure : vpmax_s8_partial_solve_wit_24_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_24 : vpmax_s8_partial_solve_wit_24.
Axiom proof_of_vpmax_s8_partial_solve_wit_25_pure : vpmax_s8_partial_solve_wit_25_pure.
Axiom proof_of_vpmax_s8_partial_solve_wit_25 : vpmax_s8_partial_solve_wit_25.

End VC_Correct.
