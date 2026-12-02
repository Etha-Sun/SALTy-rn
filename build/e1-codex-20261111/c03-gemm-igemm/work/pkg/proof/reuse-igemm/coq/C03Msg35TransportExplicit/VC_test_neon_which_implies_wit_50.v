From C03Msg35Alias04 Require Import Layouts.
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
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03IgemmActual.Tactics C03Msg35Alias04.unit_goal.
Require C03Msg35Which.VC_test_neon_which_implies_wit_50.
Lemma proof_of_test_neon_which_implies_wit_50:C03Msg35Alias04.unit_goal.test_neon_which_implies_wit_50.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_which_implies_wit_50.
pose proof(C03Msg35Which.VC_test_neon_which_implies_wit_50.proof_of_test_neon_which_implies_wit_50 : C03IgemmNew.unit_goal.test_neon_which_implies_wit_50) as HOld.
unfold C03IgemmNew.unit_goal.test_neon_which_implies_wit_50 in HOld.
destruct HOld as[HOld|HOld].
- left.
intros v_hi v_lo v_W v_Blocks v_Refs v_SC v_BC v_KS v_KC v_N v_V_2 v_nc v_c0 v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5.
pose proof(HOld v_hi v_lo v_W v_Blocks v_Refs v_SC v_BC v_KS v_KC v_N v_V_2 v_nc v_c0 v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5)as HApplied.
first[solve[exact HApplied]|eapply derivable1_trans;[exact HApplied|];
repeat match goal with|-(@exp ?T ?L)|--(@exp ?T ?R)=>let x:=fresh "witness"in apply derivable1s_exp_l;intro x;refine(@derivable1s_exp_r T _ _ x _)end;
repeat rewrite logic_equiv_andp_assoc;
repeat match goal with|-andp(coq_prop ?A)?Rest|--_=>apply coq_prop_andp_left;intro end;
repeat match goal with|-_|--andp(coq_prop ?A)?Rest=>apply coq_prop_andp_right;[|first[assumption|reflexivity]]end;
apply derivable1_refl].
- right.
intros v_hi v_lo v_W v_Blocks v_Refs v_SC v_BC v_KS v_KC v_N v_V_2 v_nc v_c0 v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5.
pose proof(HOld v_hi v_lo v_W v_Blocks v_Refs v_SC v_BC v_KS v_KC v_N v_V_2 v_nc v_c0 v_PreH1 v_PreH2 v_PreH3 v_PreH4 v_PreH5)as HApplied.
first[solve[exact HApplied]|eapply derivable1_trans;[exact HApplied|];
repeat match goal with|-(@exp ?T ?L)|--(@exp ?T ?R)=>let x:=fresh "witness"in apply derivable1s_exp_l;intro x;refine(@derivable1s_exp_r T _ _ x _)end;
repeat rewrite logic_equiv_andp_assoc;
repeat match goal with|-andp(coq_prop ?A)?Rest|--_=>apply coq_prop_andp_left;intro end;
repeat match goal with|-_|--andp(coq_prop ?A)?Rest=>apply coq_prop_andp_right;[|first[assumption|reflexivity]]end;
apply derivable1_refl].
Qed.
