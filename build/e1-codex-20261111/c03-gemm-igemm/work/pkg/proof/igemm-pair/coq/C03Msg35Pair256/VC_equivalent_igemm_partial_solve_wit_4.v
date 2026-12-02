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
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import FloatIndirect.InputMapping C03Gemm.KernelSpec IgemmConditions.
Require Import VektoRvv.RvvModel C03Msg35Support.Pairing C03Msg35Support.PairOutput.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg35Pair256.unit_goal C03IgemmActual.Tactics C03Msg35Support.PairOutput.
Lemma proof_of_equivalent_igemm_partial_solve_wit_4 : C03Msg35Pair256.unit_goal.equivalent_igemm_partial_solve_wit_4.
Proof. unfold C03Msg35Pair256.unit_goal.equivalent_igemm_partial_solve_wit_4,C03Msg35Pair256.unit_goal.equivalent_igemm_partial_solve_wit_4_aux;intro HUnused;clear HUnused;intros.
Intros.
unfold comparator_success in *.
repeat multimatch goal with H:?x= ?e|-_=>is_var x;let T:=type of x in constr_eq T Z;subst x end.
match goal with |-?P |-- _=>multimatch P with context[FloatArray.full ?c ?n ?xs]=>prop_apply(FloatArray.full_length_range c n xs);let HR:=fresh in Intros_p HR;change StoreFloatAsElement.sizeA with 4 in HR;repeat rewrite sizeof_float in HR;change addr_max_unsigned with 18446744073709551615 in HR end end.
entailer_with ltac:(first[assumption|reflexivity|tauto|lia|nia]).
Qed.
