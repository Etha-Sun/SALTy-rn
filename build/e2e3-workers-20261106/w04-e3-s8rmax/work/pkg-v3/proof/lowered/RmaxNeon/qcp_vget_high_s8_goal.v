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

(*----- Function qcp_vget_high_s8 -----*)

Definition qcp_vget_high_s8_return_wit_1 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) (retval: Z) (PreH1 : (retval = (pack8 (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15)))) ,
  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (retval = (pack8 (a8) (a9) (a10) (a11) (a12) (a13) (a14) (a15))) ”
  &&  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure := 
(
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a15 <= 127) ” 
  &&  “ ((-128) <= a15) ” 
  &&  “ (a14 <= 127) ” 
  &&  “ ((-128) <= a14) ” 
  &&  “ (a13 <= 127) ” 
  &&  “ ((-128) <= a13) ” 
  &&  “ (a12 <= 127) ” 
  &&  “ ((-128) <= a12) ” 
  &&  “ (a11 <= 127) ” 
  &&  “ ((-128) <= a11) ” 
  &&  “ (a10 <= 127) ” 
  &&  “ ((-128) <= a10) ” 
  &&  “ (a9 <= 127) ” 
  &&  “ ((-128) <= a9) ” 
  &&  “ (a8 <= 127) ” 
  &&  “ ((-128) <= a8) ”
) \/
(
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a8) ” 
  &&  “ (a8 <= 127) ” 
  &&  “ ((-128) <= a9) ” 
  &&  “ (a9 <= 127) ” 
  &&  “ ((-128) <= a10) ” 
  &&  “ (a10 <= 127) ” 
  &&  “ ((-128) <= a11) ” 
  &&  “ (a11 <= 127) ” 
  &&  “ ((-128) <= a12) ” 
  &&  “ (a12 <= 127) ” 
  &&  “ ((-128) <= a13) ” 
  &&  “ (a13 <= 127) ” 
  &&  “ ((-128) <= a14) ” 
  &&  “ (a14 <= 127) ” 
  &&  “ ((-128) <= a15) ” 
  &&  “ (a15 <= 127) ”
).

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_1 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a8) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_2 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a8 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_3 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a9) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_4 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a9 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_5 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a10) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_6 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a10 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_7 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a11) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_8 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a11 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_9 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a12) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_10 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a12 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_11 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a13) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_12 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a13 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_13 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a14) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_14 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a14 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_15 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ ((-128) <= a15) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_pure_split_goal_16 := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((( &( "a" ) )) # Ptr  |-> a_pre)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a15 <= 127) ”
.

Definition qcp_vget_high_s8_partial_solve_wit_1_aux := 
forall (a_pre: Z) (a15: Z) (a14: Z) (a13: Z) (a12: Z) (a11: Z) (a10: Z) (a9: Z) (a8: Z) (a7: Z) (a6: Z) (a5: Z) (a4: Z) (a3: Z) (a2: Z) (a1: Z) (a0: Z) ,
  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
|--
  “ (a15 <= 127) ” 
  &&  “ ((-128) <= a15) ” 
  &&  “ (a14 <= 127) ” 
  &&  “ ((-128) <= a14) ” 
  &&  “ (a13 <= 127) ” 
  &&  “ ((-128) <= a13) ” 
  &&  “ (a12 <= 127) ” 
  &&  “ ((-128) <= a12) ” 
  &&  “ (a11 <= 127) ” 
  &&  “ ((-128) <= a11) ” 
  &&  “ (a10 <= 127) ” 
  &&  “ ((-128) <= a10) ” 
  &&  “ (a9 <= 127) ” 
  &&  “ ((-128) <= a9) ” 
  &&  “ (a8 <= 127) ” 
  &&  “ ((-128) <= a8) ”
  &&  ((&((a_pre)  # "int8x16_t" ->ₛ "s0")) # Char  |-> a0)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s1")) # Char  |-> a1)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s2")) # Char  |-> a2)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s3")) # Char  |-> a3)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s4")) # Char  |-> a4)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s5")) # Char  |-> a5)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s6")) # Char  |-> a6)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s7")) # Char  |-> a7)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s8")) # Char  |-> a8)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s9")) # Char  |-> a9)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s10")) # Char  |-> a10)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s11")) # Char  |-> a11)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s12")) # Char  |-> a12)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s13")) # Char  |-> a13)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s14")) # Char  |-> a14)
  **  ((&((a_pre)  # "int8x16_t" ->ₛ "s15")) # Char  |-> a15)
.

Definition qcp_vget_high_s8_partial_solve_wit_1 := qcp_vget_high_s8_partial_solve_wit_1_pure -> qcp_vget_high_s8_partial_solve_wit_1_aux.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_qcp_vget_high_s8_return_wit_1 : qcp_vget_high_s8_return_wit_1.
Axiom proof_of_qcp_vget_high_s8_partial_solve_wit_1_pure : qcp_vget_high_s8_partial_solve_wit_1_pure.
Axiom proof_of_qcp_vget_high_s8_partial_solve_wit_1 : qcp_vget_high_s8_partial_solve_wit_1.

End VC_Correct.
