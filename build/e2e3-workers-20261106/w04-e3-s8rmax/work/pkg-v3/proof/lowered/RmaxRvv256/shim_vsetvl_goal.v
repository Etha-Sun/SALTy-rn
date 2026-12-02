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

(*----- Function __riscv_vsetvl_e8m8 -----*)

Definition __riscv_vsetvl_e8m8_safety_wit_1 := 
forall (avl_pre: Z) (PreH1 : (0 < avl_pre)) (PreH2 : (avl_pre <= INT64_MAX)) ,
  ((( &( "avl" ) )) # UInt64  |-> avl_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition __riscv_vsetvl_e8m8_safety_wit_2 := 
forall (avl_pre: Z) (PreH1 : (avl_pre >= 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  ((( &( "avl" ) )) # UInt64  |-> avl_pre)
|--
  “ (256 <= INT_MAX) ” 
  &&  “ ((INT_MIN) <= 256) ”
.

Definition __riscv_vsetvl_e8m8_return_wit_1 := 
(
forall (avl_pre: Z) (PreH1 : (avl_pre >= 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  TT && emp 
|--
  “ (vsetvl_rel 256 avl_pre 256 ) ” 
  &&  “ (1 <= 256) ” 
  &&  “ (256 <= avl_pre) ”
  &&  emp
) \/
(
forall (avl_pre: Z) (PreH1 : (avl_pre >= 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  TT && emp 
|--
  “ (vsetvl_rel 256 avl_pre 256 ) ”
  &&  emp
).

Definition __riscv_vsetvl_e8m8_return_wit_1_split_goal_1 := 
forall (avl_pre: Z) (PreH1 : (avl_pre >= 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  (vsetvl_rel 256 avl_pre 256 )
.

Definition __riscv_vsetvl_e8m8_return_wit_2 := 
(
forall (avl_pre: Z) (PreH1 : (avl_pre < 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  TT && emp 
|--
  “ (vsetvl_rel 256 avl_pre avl_pre ) ” 
  &&  “ (1 <= avl_pre) ” 
  &&  “ (avl_pre <= avl_pre) ”
  &&  emp
) \/
(
forall (avl_pre: Z) (PreH1 : (avl_pre < 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  TT && emp 
|--
  “ (vsetvl_rel 256 avl_pre avl_pre ) ”
  &&  emp
).

Definition __riscv_vsetvl_e8m8_return_wit_2_split_goal_1 := 
forall (avl_pre: Z) (PreH1 : (avl_pre < 256)) (PreH2 : (0 < avl_pre)) (PreH3 : (avl_pre <= INT64_MAX)) ,
  (vsetvl_rel 256 avl_pre avl_pre )
.

Module Type VC_Correct.

Include rmax_char_Strategy_Correct.
Include mod1_Strategy_Correct.

Axiom proof_of___riscv_vsetvl_e8m8_safety_wit_1 : __riscv_vsetvl_e8m8_safety_wit_1.
Axiom proof_of___riscv_vsetvl_e8m8_safety_wit_2 : __riscv_vsetvl_e8m8_safety_wit_2.
Axiom proof_of___riscv_vsetvl_e8m8_return_wit_1 : __riscv_vsetvl_e8m8_return_wit_1.
Axiom proof_of___riscv_vsetvl_e8m8_return_wit_2 : __riscv_vsetvl_e8m8_return_wit_2.

End VC_Correct.
