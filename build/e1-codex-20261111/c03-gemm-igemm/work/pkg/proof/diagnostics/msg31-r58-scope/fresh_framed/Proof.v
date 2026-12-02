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
From C03R58Fresh_Framed Require Import unit_goal.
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

Lemma proof_of_merge_scope_probe_safety_wit_1 : merge_scope_probe_safety_wit_1.
Proof. unfold merge_scope_probe_safety_wit_1;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_safety_wit_2 : merge_scope_probe_safety_wit_2.
Proof. unfold merge_scope_probe_safety_wit_2;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_safety_wit_3 : merge_scope_probe_safety_wit_3.
Proof. unfold merge_scope_probe_safety_wit_3;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_safety_wit_4 : merge_scope_probe_safety_wit_4.
Proof. unfold merge_scope_probe_safety_wit_4;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_safety_wit_5 : merge_scope_probe_safety_wit_5.
Proof. unfold merge_scope_probe_safety_wit_5;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_safety_wit_6 : merge_scope_probe_safety_wit_6.
Proof. unfold merge_scope_probe_safety_wit_6;intros;entailer!. Qed.
Lemma proof_of_merge_scope_probe_entail_wit_1 : merge_scope_probe_entail_wit_1.
Proof. unfold merge_scope_probe_entail_wit_1;intros;subst;Exists 0;entailer!. Qed.
Lemma proof_of_merge_scope_probe_entail_wit_2 : merge_scope_probe_entail_wit_2.
Proof. unfold merge_scope_probe_entail_wit_2;intros;Exists (MergeV_2+1);entailer!. Qed.
Lemma proof_of_merge_scope_probe_return_wit_1 : merge_scope_probe_return_wit_1.
Proof. unfold merge_scope_probe_return_wit_1;intros;assert (E: MergeV+1=N) by lia;rewrite E;apply derivable1_refl. Qed.
