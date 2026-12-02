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
Require Import VektoRvv.RvvModel.
Require Import FloatIndirect.InputMapping C03Gemm.KernelSpec IgemmConditions.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg35PublicRvv512.unit_goal C03IgemmActual.Tactics C03Msg35Support.Representation.
Ltac pure_checked ::= unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];first[lia|nia].
Lemma proof_of_observe_pointer_return_wit_1 : C03Msg35PublicRvv512.unit_goal.observe_pointer_return_wit_1.
Proof. unfold C03Msg35PublicRvv512.unit_goal.observe_pointer_return_wit_1;left;intros. Intros.

unfold total_depth in *.
repeat match goal with H:Zlength ?refs= ?n|-_=>progress rewrite H in * end.
repeat multimatch goal with
| H:context[(?k÷4)*(?e÷8)]|-_=>progress rewrite(Z.mul_comm(k÷4)(e÷8))in *
| |-context[(?k÷4)*(?e÷8)]=>progress rewrite(Z.mul_comm(k÷4)(e÷8))in *
end.
repeat multimatch goal with |-?P |-- _=>
 multimatch P with context[store_ptr ?p ?v]=>
 tryif(match goal with H:0<=v|-_=>idtac end)then fail else
 prop_apply(valid_store_ptr p v);Intros_p PtrFact;destruct PtrFact as[_ PtrFact];unfold valid_ptr_value in PtrFact;destruct PtrFact
 end end.

entailer_with ltac:(first[assumption|reflexivity|lia|nia]).
Qed.
