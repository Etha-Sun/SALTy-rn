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
Lemma proof_of_public_rvv_igemm_entail_wit_1 : C03Msg35PublicRvv512.unit_goal.public_rvv_igemm_entail_wit_1.
Proof. unfold C03Msg35PublicRvv512.unit_goal.public_rvv_igemm_entail_wit_1;left;intros. Intros.

unfold total_depth in *.
repeat match goal with H:Zlength ?refs= ?n|-_=>progress rewrite H in * end.
repeat multimatch goal with
| H:context[(?k÷4)*(?e÷8)]|-_=>progress rewrite(Z.mul_comm(k÷4)(e÷8))in *
| |-context[(?k÷4)*(?e÷8)]=>progress rewrite(Z.mul_comm(k÷4)(e÷8))in *
end.
repeat multimatch goal with HM:input_mapping ?K ?z ?off ?es ?refs ?blocks,HL:Zlength ?refs= ?E|-_=>
 tryif(match goal with H:0<=off|-_=>idtac end)then fail else let HH:=fresh in assert(HH:0<=off)by(eapply mapping_offset_nonnegative;[rewrite HL;rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia|exact HM])end.
idtac "BASES".
repeat multimatch goal with |-?L |-- _=>multimatch L with context[PtrArray.full ?a ?n ?es]=>
 tryif(match goal with H:0<=a|-_=>idtac end)then fail else prop_apply(ptr_array_base_nonnegative a n es ltac:(rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia));let HB:=fresh "Hbase"in Intros_p HB end end.
repeat multimatch goal with HM:packed_wf ?n ?k ?w ?m|-?L |-- _=>multimatch L with context[packed_heap ?a ?n ?k ?w ?m]=>
 idtac "PACKED";tryif(match goal with H:0<=a|-_=>idtac end)then fail else prop_apply(packed_base_nonnegative a n k w m ltac:(lia)ltac:(apply Z.mul_nonneg_nonneg;apply Z.quot_pos;lia)HM);let HB:=fresh "Hbase"in Intros_p HB end end.
repeat multimatch goal with |-?L |-- _=>multimatch L with context[output_rows 1 ?c ?cm ?n]=>
 tryif(match goal with H:0<=c|-_=>idtac end)then fail else idtac "OUTPUT";prop_apply(output_base_nonnegative c cm n ltac:(lia));let HB:=fresh "Hbase"in Intros_p HB end end.
repeat multimatch goal with |-?L |-- _=>multimatch L with context[store_float ?a ?v]=>
 tryif(match goal with H:isvalidptr_float a|-_=>idtac end)then fail else idtac "FLOAT";prop_apply(valid_store_float a v);let HB:=fresh "Hbase"in Intros_p HB end end.
repeat match goal with H:isvalidptr_float _|-_=>unfold isvalidptr_float in H end.
repeat multimatch goal with H:?x= ?e|-_=>is_var x;subst x end.

entailer_with ltac:(first[assumption|reflexivity|lia|nia]).
Qed.
