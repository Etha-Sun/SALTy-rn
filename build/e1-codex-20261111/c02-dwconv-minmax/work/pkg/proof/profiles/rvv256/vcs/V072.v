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
From DwconvRvv256 Require Import kernel_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import VektoRvv.RvvModel.
Require Import Dwconv.SourceModel Dwconv.ArrayBorrow Dwconv.OutputBorrow.
Require Import DwconvRvv256.Registers.
Local Open Scope sac.

From Dwconv Require Import SourceWindowTactics SourceAddresses KernelTactics NeonKernelTactics NeonTailTactics KernelAddresses RvvStoreBridge RvvKernelTactics RvvFinishTactics RvvMemoryTactics.
Lemma proof_of_test_rvv_partial_solve_wit_22_pure : test_rvv_partial_solve_wit_22_pure.
Proof. timeout 90 (unfold test_rvv_partial_solve_wit_22_pure; first [ solve [ left; source_prepare; try unfold UndefStructPredvfloat32m4_t in *; source_prepare; rewrite ?FloatArray.undef_full_empty in *; first [solve [source_return;source_borrow;source_frame_fast] | solve [source_borrow;source_frame_fast] | solve [source_return;source_frame_fast] | solve [source_frame_fast] | entailer!]; try (unfold INT_MAX,INT_MIN;lia); try lia ] | solve [ right; source_prepare; try unfold UndefStructPredvfloat32m4_t in *; source_prepare; rewrite ?FloatArray.undef_full_empty in *; first [solve [source_return;source_borrow;source_frame_fast] | solve [source_borrow;source_frame_fast] | solve [source_return;source_frame_fast] | solve [source_frame_fast] | entailer!]; try (unfold INT_MAX,INT_MIN;lia); try lia ] | solve [ source_prepare; try unfold UndefStructPredvfloat32m4_t in *; source_prepare; rewrite ?FloatArray.undef_full_empty in *; first [solve [source_return;source_borrow;source_frame_fast] | solve [source_borrow;source_frame_fast] | solve [source_return;source_frame_fast] | solve [source_frame_fast] | entailer!]; try (unfold INT_MAX,INT_MIN;lia); try lia ] ]). Qed.
Print Assumptions proof_of_test_rvv_partial_solve_wit_22_pure.
