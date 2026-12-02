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
Ltac choose_alias_case :=
 lazymatch goal with
 | |- _ |-- ?x || ?y => first [
   eapply derivable1_trans; [|apply (derivable1_orp_intros1 x y)];choose_alias_case
  |eapply derivable1_trans; [|apply (derivable1_orp_intros2 x y)];choose_alias_case]
 | _ => solve [entailer!]
 end.

Ltac pure_checked := unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];lia.

Lemma proof_of_test_neon_which_implies_wit_87:test_neon_which_implies_wit_87.
Proof. unfold test_neon_which_implies_wit_87;left;intros;unfold cursor_state in *;destruct PreH3 as [H|H];[lia|];repeat match goal with H:_/\_ |- _=>destruct H end;repeat rewrite Z.rem_mod_nonneg in * by lia;rewrite (Z.quot_div_nonneg (N0-nc) 8 ltac:(lia) ltac:(lia)) in *;entailer!. Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_which_implies_wit_87.
