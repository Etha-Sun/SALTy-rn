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


Require Import C03Msg33Rvv256.unit_goal C03IgemmActual.Tactics C03Msg27Support.RvvArithmetic C03Msg30Support.SelectedAddress C03Msg27Support.ClampVV C03IgemmSupport.ZeroNormalize C03Msg29bLoadSupport.IgemmLoadBounds C03Msg27Support.FloatFour.
Lemma proof_of_test_rvv_which_implies_wit_84:C03Msg33Rvv256.unit_goal.test_rvv_which_implies_wit_84.
Proof. unfold C03Msg33Rvv256.unit_goal.test_rvv_which_implies_wit_84.
lazymatch goal with |-or _ _=>left|_=>idtac end;intros;subst;repeat rewrite sizeof_float in *;qcp_zero_normalize.
set(X:=input_address Blocks Refs (KS ÷ 8-p))in *;
set(L:=input_window Blocks Refs (KC ÷ 4)(KS ÷ 8-p))in *;
set(i:=(a0-X) ÷ 4)in *;
assert(E:X+4*i=a0)by(pose proof(Z.quot_rem(a0-X)4 ltac:(lia))as DQ;change(a0-X=4*i+(a0-X)%4)in DQ;lia).
pose proof(four_view_close X (KC ÷ 4) i L ltac:(lia) ltac:(lia) ltac:(assumption))as HH;
unfold four_cells,four_frame in HH;rewrite E in HH;qcp_zero_normalize;
repeat progress rewrite <-logic_equiv_andp_assoc;apply _derivable1_andp_intros;[pure_checked|].
try change (1*4) with 4 in *;try change (2*4) with 8 in *;try change (3*4) with 12 in *.
eapply derivable1_trans;[|exact HH];cancel_checked.
Qed.
