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
From HvxLib Require Import smoke_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import HvxLib.HvxModel.
Require Import HvxLib.HvxMem.
Require Import HvxLib.HvxStructModel.
Local Open Scope sac.

Lemma proof_of_smoke_return_wit_1 : smoke_return_wit_1.
Proof. Admitted. 

Lemma proof_of_smoke_partial_solve_wit_1 : smoke_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_smoke_load_return_wit_1 : smoke_load_return_wit_1.
Proof. Admitted. 

Lemma proof_of_smoke_load_partial_solve_wit_1_pure : smoke_load_partial_solve_wit_1_pure.
Proof. Admitted. 

Lemma proof_of_smoke_load_partial_solve_wit_1 : smoke_load_partial_solve_wit_1.
Proof. Admitted. 

Lemma proof_of_smoke_store_return_wit_1 : smoke_store_return_wit_1.
Proof. Admitted. 

Lemma proof_of_smoke_store_partial_solve_wit_1_pure : smoke_store_partial_solve_wit_1_pure.
Proof. Admitted. 

Lemma proof_of_smoke_store_partial_solve_wit_1 : smoke_store_partial_solve_wit_1.
Proof. Admitted. 

