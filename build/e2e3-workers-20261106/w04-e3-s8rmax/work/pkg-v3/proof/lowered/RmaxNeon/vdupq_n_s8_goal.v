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

(*----- Function vdupq_n_s8 -----*)

Definition vdupq_n_s8_return_wit_1 := 
forall (v_pre: Z) (record_return: Z) (PreH1 : ((-128) <= v_pre)) (PreH2 : (v_pre <= 127)) ,
  ((&((record_return)  # "int8x16_t" ->ₛ "s15")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s14")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s13")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s12")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s11")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s10")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s9")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s8")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s7")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s6")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s5")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s4")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s3")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s2")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s1")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s0")) # Char  |-> v_pre)
|--
  ((&((record_return)  # "int8x16_t" ->ₛ "s0")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s1")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s2")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s3")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s4")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s5")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s6")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s7")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s8")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s9")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s10")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s11")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s12")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s13")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s14")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s15")) # Char  |-> v_pre)
.

Definition vdupq_n_s8_partial_solve_wit_1 := 
forall (v_pre: Z) (record_return: Z) (PreH1 : ((-128) <= v_pre)) (PreH2 : (v_pre <= 127)) ,
  (UndefStructPredint8x16_t record_return )
  **  ((&(( &( "r" ) )->ₛ "s15")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s14")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s13")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s12")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s11")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s10")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s9")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s8")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s7")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s6")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s5")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s4")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s3")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s2")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s1")) # Char  |-> v_pre)
  **  ((&(( &( "r" ) )->ₛ "s0")) # Char  |-> v_pre)
|--
  “ ((-128) <= v_pre) ” 
  &&  “ (v_pre <= 127) ”
  &&  ((&((record_return)  # "int8x16_t" ->ₛ "s15")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s15")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s14")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s14")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s13")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s13")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s12")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s12")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s11")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s11")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s10")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s10")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s9")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s9")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s8")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s8")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s7")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s7")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s6")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s6")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s5")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s5")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s4")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s4")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s3")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s3")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s2")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s2")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s1")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s1")) # Char  |-> v_pre)
  **  ((&((record_return)  # "int8x16_t" ->ₛ "s0")) # Char  |->_)
  **  ((&(( &( "r" ) )->ₛ "s0")) # Char  |-> v_pre)
.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_vdupq_n_s8_return_wit_1 : vdupq_n_s8_return_wit_1.
Axiom proof_of_vdupq_n_s8_partial_solve_wit_1 : vdupq_n_s8_partial_solve_wit_1.

End VC_Correct.
