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

(*----- Function qcp_max_s8 -----*)

Definition qcp_max_s8_return_wit_1 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre > y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  TT && emp 
|--
  “ (x_pre = (zmax (x_pre) (y_pre))) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre > y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  TT && emp 
|--
  “ (x_pre = (zmax (x_pre) (y_pre))) ”
  &&  emp
).

Definition qcp_max_s8_return_wit_1_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre > y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  (x_pre = (zmax (x_pre) (y_pre)))
.

Definition qcp_max_s8_return_wit_2 := 
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre <= y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  TT && emp 
|--
  “ (y_pre = (zmax (x_pre) (y_pre))) ”
  &&  emp
) \/
(
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre <= y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  TT && emp 
|--
  “ (y_pre = (zmax (x_pre) (y_pre))) ”
  &&  emp
).

Definition qcp_max_s8_return_wit_2_split_goal_1 := 
forall (y_pre: Z) (x_pre: Z) (PreH1 : (x_pre <= y_pre)) (PreH2 : ((-128) <= x_pre)) (PreH3 : (x_pre <= 127)) (PreH4 : ((-128) <= y_pre)) (PreH5 : (y_pre <= 127)) ,
  (y_pre = (zmax (x_pre) (y_pre)))
.

Module Type VC_Correct.

Include byte_arrays_Strategy_Correct.

Axiom proof_of_qcp_max_s8_return_wit_1 : qcp_max_s8_return_wit_1.
Axiom proof_of_qcp_max_s8_return_wit_2 : qcp_max_s8_return_wit_2.

End VC_Correct.
