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

(*----- Function qcp_assert -----*)

Definition qcp_assert_return_wit_1 := 
forall (c_pre: Z) (PreH1 : (c_pre <> 0)) ,
  TT && emp 
|--
  TT && emp 
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of_qcp_assert_return_wit_1 : qcp_assert_return_wit_1.

End VC_Correct.
