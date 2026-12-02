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

(*----- Function qcp_p_vmv_x_s_i8m1_i8 -----*)

Definition qcp_p_vmv_x_s_i8m1_i8_safety_wit_1 := 
forall (qcp_a0_pre: Z) (B: (@list Z)) ,
  ((( &( "qcp_a0" ) )) # Ptr  |-> qcp_a0_pre)
  **  (CharArray.full &((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ (0 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 0) ”
.

Definition qcp_p_vmv_x_s_i8m1_i8_return_wit_1 := 
forall (qcp_a0_pre: Z) (B: (@list Z)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  “ ((Znth 0 B 0) = (Znth (0) (B) (0))) ”
  &&  (CharArray.full &((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
.

Definition qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1 := 
forall (qcp_a0_pre: Z) (B: (@list Z)) ,
  (CharArray.full &((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") 64 B )
|--
  (((&((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") + (0 * sizeof(CHAR)))) # Char  |-> (Znth 0 B 0))
  **  (CharArray.missing_i &((qcp_a0_pre)  # "vint8m1_t" ->ₛ "s") 0 0 64 B )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_p_vmv_x_s_i8m1_i8_safety_wit_1 : qcp_p_vmv_x_s_i8m1_i8_safety_wit_1.
Axiom proof_of_qcp_p_vmv_x_s_i8m1_i8_return_wit_1 : qcp_p_vmv_x_s_i8m1_i8_return_wit_1.
Axiom proof_of_qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1 : qcp_p_vmv_x_s_i8m1_i8_partial_solve_wit_1.

End VC_Correct.
