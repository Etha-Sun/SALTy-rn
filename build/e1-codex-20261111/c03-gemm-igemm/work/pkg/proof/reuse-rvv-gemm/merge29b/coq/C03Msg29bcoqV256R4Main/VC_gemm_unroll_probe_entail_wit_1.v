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
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.OutputState.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.ProbeGeometry C03Gemm.OutputFinish C03Gemm.Progress RvvVector RvvOriginalVector C03Conditions.Conditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg29bcoqV256R4Main.unit_goal C03IgemmActual.Tactics.
Lemma proof_of_gemm_unroll_probe_entail_wit_1:C03Msg29bcoqV256R4Main.unit_goal.gemm_unroll_probe_entail_wit_1.
Proof. unfold C03Msg29bcoqV256R4Main.unit_goal.gemm_unroll_probe_entail_wit_1;lazymatch goal with |- or _ _=>left|_=>idtac end;intros;subst;repeat rewrite sizeof_float in *;repeat match goal with H:NeonLib.bits32 ?x=NeonLib.bits32 ?y|-_=>apply(f_equal NeonLib.of32)in H;repeat rewrite NeonLib.of32_bits32 in H;subst end;Exists V3_1_2 V3_0_2 V2_1_2 V2_0_2 V1_1_2 V1_0_2 V0_1_2 V0_0_2. structural_checked. Qed.
