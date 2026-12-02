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
Require Import VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import FloatIndirect.InputMapping C03Gemm.RowsHeap IgemmCursor.
Require Import C03Gemm.KernelSpec C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress IgemmModel.
Require Import RvvVector RvvOriginalVector IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg33Rvv256.unit_goal C03Msg33Rvv256.Layouts C03IgemmActual.Tactics C03Msg27Support.AddressEq C03IgemmSupport.ZeroNormalize.
Ltac align_resource_arguments :=
repeat multimatch goal with |- ?P |-- ?Q =>
 first[
 multimatch Q with context[FloatArray.undef_full ?a ?n]=>
 multimatch P with context[FloatArray.undef_full ?b ?n]=>
 let E:=fresh in assert(E:a=b)by first[ring|lia];progress rewrite E
 end end
 | multimatch Q with context[out_state ?mr ?c ?cm ?n ?k ?A ?W ?lo ?hi (uniform ?a)]=>
 multimatch P with context[out_state mr c cm n k A W lo hi (uniform ?b)]=>
 let E:=fresh in assert(E:a=b)by first[ring|lia];progress rewrite E
 end end]
end.
Lemma proof_of_test_rvv_partial_solve_wit_289:C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_289.
Proof. unfold C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_289,C03Msg33Rvv256.unit_goal.test_rvv_partial_solve_wit_289_aux.
intro HUnused;clear HUnused.
lazymatch goal with |-or _ _=>left|_=>idtac end;intros;subst;qcp_zero_normalize;repeat rewrite sizeof_float in *;repeat rewrite Z.add_0_r in *;repeat rewrite Z.sub_0_r in *.
try unfold UndefStructPredvfloat32m4_t in *;normalize_register_fields;align_resource_arguments;structural_checked.
Qed.
