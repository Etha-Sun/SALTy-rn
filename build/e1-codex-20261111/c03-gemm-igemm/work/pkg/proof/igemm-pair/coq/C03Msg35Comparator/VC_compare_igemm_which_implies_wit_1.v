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
Require Import C03Msg35Support.Pairing.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg35Comparator.unit_goal C03IgemmActual.Tactics C03Msg35Support.Pairing.
Lemma proof_of_compare_igemm_which_implies_wit_1 : C03Msg35Comparator.unit_goal.compare_igemm_which_implies_wit_1.
Proof. unfold C03Msg35Comparator.unit_goal.compare_igemm_which_implies_wit_1;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
repeat multimatch goal with H:?x= ?e|-_=>is_var x;let T:=type of x in constr_eq T Z;subst x end.
repeat rewrite sizeof_float in *.
unfold comparator_success in *.
match goal with |-FloatArray.full ?x ?n ?xs |-- _=>
 multimatch goal with HI:0<= ?i, HJ:?i< ?n|-_=>
 sep_apply(FloatArray.full_split_to_missing_i x i n xs fp32_zero ltac:(lia));
 unfold StoreFloatAsElement.storeA;change StoreFloatAsElement.sizeA with 4 in *;entailer!
 end end.
Qed.
