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

(*----- Function qcp_pack8 -----*)

Definition qcp_pack8_safety_wit_1 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (m7_pre) (8)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_2 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_3 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_4 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_5 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_6 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m2_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_safety_wit_7 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((( &( "r" ) )) # UInt64  |-> (unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m2_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m1_pre) (8)) )) (64)))
  **  ((( &( "m0" ) )) # Char  |-> m0_pre)
  **  ((( &( "m1" ) )) # Char  |-> m1_pre)
  **  ((( &( "m2" ) )) # Char  |-> m2_pre)
  **  ((( &( "m3" ) )) # Char  |-> m3_pre)
  **  ((( &( "m4" ) )) # Char  |-> m4_pre)
  **  ((( &( "m5" ) )) # Char  |-> m5_pre)
  **  ((( &( "m6" ) )) # Char  |-> m6_pre)
  **  ((( &( "m7" ) )) # Char  |-> m7_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition qcp_pack8_return_wit_1 := 
(
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m2_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m1_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m0_pre) (8)) )) (64)) = (pack8 (m0_pre) (m1_pre) (m2_pre) (m3_pre) (m4_pre) (m5_pre) (m6_pre) (m7_pre))) ”
  &&  emp
) \/
(
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  TT && emp 
|--
  “ ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m2_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m1_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m0_pre) (8)) )) (64)) = (pack8 (m0_pre) (m1_pre) (m2_pre) (m3_pre) (m4_pre) (m5_pre) (m6_pre) (m7_pre))) ”
  &&  emp
).

Definition qcp_pack8_return_wit_1_split_goal_1 := 
forall (m7_pre: Z) (m6_pre: Z) (m5_pre: Z) (m4_pre: Z) (m3_pre: Z) (m2_pre: Z) (m1_pre: Z) (m0_pre: Z) (PreH1 : ((-128) <= m0_pre)) (PreH2 : (m0_pre <= 127)) (PreH3 : ((-128) <= m1_pre)) (PreH4 : (m1_pre <= 127)) (PreH5 : ((-128) <= m2_pre)) (PreH6 : (m2_pre <= 127)) (PreH7 : ((-128) <= m3_pre)) (PreH8 : (m3_pre <= 127)) (PreH9 : ((-128) <= m4_pre)) (PreH10 : (m4_pre <= 127)) (PreH11 : ((-128) <= m5_pre)) (PreH12 : (m5_pre <= 127)) (PreH13 : ((-128) <= m6_pre)) (PreH14 : (m6_pre <= 127)) (PreH15 : ((-128) <= m7_pre)) (PreH16 : (m7_pre <= 127)) ,
  ((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (((unsigned_last_nbits (m7_pre) (8)) * 256 )) (64)) + (unsigned_last_nbits (m6_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m5_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m4_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m3_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m2_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m1_pre) (8)) )) (64)) * 256 )) (64)) + (unsigned_last_nbits (m0_pre) (8)) )) (64)) = (pack8 (m0_pre) (m1_pre) (m2_pre) (m3_pre) (m4_pre) (m5_pre) (m6_pre) (m7_pre)))
.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_qcp_pack8_safety_wit_1 : qcp_pack8_safety_wit_1.
Axiom proof_of_qcp_pack8_safety_wit_2 : qcp_pack8_safety_wit_2.
Axiom proof_of_qcp_pack8_safety_wit_3 : qcp_pack8_safety_wit_3.
Axiom proof_of_qcp_pack8_safety_wit_4 : qcp_pack8_safety_wit_4.
Axiom proof_of_qcp_pack8_safety_wit_5 : qcp_pack8_safety_wit_5.
Axiom proof_of_qcp_pack8_safety_wit_6 : qcp_pack8_safety_wit_6.
Axiom proof_of_qcp_pack8_safety_wit_7 : qcp_pack8_safety_wit_7.
Axiom proof_of_qcp_pack8_return_wit_1 : qcp_pack8_return_wit_1.

End VC_Correct.
