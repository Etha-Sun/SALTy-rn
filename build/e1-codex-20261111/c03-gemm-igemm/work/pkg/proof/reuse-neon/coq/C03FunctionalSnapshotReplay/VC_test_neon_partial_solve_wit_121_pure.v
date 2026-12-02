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
From C03GemmFunctionalSnapshot Require Import unit_goal.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope Z_scope.
Local Open Scope sets.
Local Open Scope string_scope.
Local Open Scope list.
Import Snaive_C_Rules64.
Require Import NeonLib.NeonLib.
Require Import C03Gemm.KernelSpec C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Local Open Scope sac.


From C03GemmFunctionalSnapshot Require Import Layouts.
From C03FastFrame Require Import FastFrame.
From C03FastInt Require Import IntegerNormalization.
From C03ReadGeometryC Require Import ReadGeometryC.
Require Import GroupContext.
Lemma proof_of_test_neon_partial_solve_wit_121_pure:test_neon_partial_solve_wit_121_pure.
Proof. unfold test_neon_partial_solve_wit_121_pure;left;intros;repeat rewrite sizeof_float in *;repeat match goal with H : ?av = ?base + ?total - ?rem |- _ => progress rewrite H end;pose proof(read_delta_geometry_C AB2 KC0 k 1 ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(assumption) ltac:(apply positive_four_C;assumption)) as [HL [HU HE]];unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj|apply Z.le_refl]. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_partial_solve_wit_121_pure.
