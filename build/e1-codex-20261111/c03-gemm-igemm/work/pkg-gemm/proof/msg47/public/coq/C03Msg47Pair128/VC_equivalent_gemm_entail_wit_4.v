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
Require Import C03Gemm.KernelSpec C03Gemm.ProbeGeometry C03Gemm.CursorModel C03Gemm.OutputState C03Gemm.OutputFinish C03Gemm.VectorModel C03Gemm.PackedFacts C03Gemm.Progress VektoRvv.RvvModel.
Require Import C03Gemm.KernelSpec C03Conditions.Conditions VektoRvv.RvvModel.
Require Import C03Msg35Support.Pairing C03Msg47Public.RowPair.
Local Open Scope sac.
From C03Memory Require Import exact_array_strategy_goal.
From C03Memory Require Import exact_array_strategy_proof.
From neon_array Require Import neon_array_strategy_goal.
From neon_array Require Import neon_array_strategy_proof.


Require Import C03Msg47Pair128.unit_goal C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg27Support.EntryFacts C03Msg47Public.Facts C03Msg47Public.RowPair.
Lemma proof_of_equivalent_gemm_entail_wit_4 : C03Msg47Pair128.unit_goal.equivalent_gemm_entail_wit_4.
Proof. unfold C03Msg47Pair128.unit_goal.equivalent_gemm_entail_wit_4;lazymatch goal with|-or _ _=>left|_=>idtac end;intros.

Intros.
repeat multimatch goal with H : ?x = ?e |- _ =>is_var x;let ty:=type of x in constr_eq ty Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *.
qcp_zero_normalize.
pose proof private_vf2_ok as HV2;pose proof private_vf4_ok as HV4.
repeat multimatch goal with |-?P|--_=>multimatch P with context[store_ptr ?p ?v]=>
 tryif(match goal with H:0<=v|-_=>idtac end)then fail 0 else
 prop_apply(valid_store_ptr p v);Intros_p PtrFact;destruct PtrFact as[_ PtrFact];unfold valid_ptr_value in PtrFact;destruct PtrFact end end.
repeat multimatch goal with |-context[row_alias ?mr ?r]=>
 let ty:=constr:(0<=row_alias mr r<mr)in
 tryif(match goal with _:ty|-_=>idtac end)then fail 0 else(
 let H:=fresh "HRow47"in pose proof(row_alias_range mr r ltac:(lia)ltac:(lia))as H)end.
repeat match goal with H:_ /\ _|-_=>destruct H end.
try unfold probe_geometry in *.
repeat match goal with H:_ /\ _|-_=>destruct H end.
repeat rewrite Z.quot_div_nonneg in * by lia.
repeat rewrite Z.rem_mod_nonneg in * by lia.

unfold comparator_success in *.

repeat multimatch goal with |-context[unsigned_last_nbits ?x 64]=>
 lazymatch x with context[unsigned_last_nbits _ _]=>fail 0|_=>idtac end;
 let HB:=fresh "HWord47"in assert(HB:0<=x<2^64)by(first[lia|nia]);rewrite(unsigned_last_nbits_eq x 64 HB);clear HB end.

repeat multimatch goal with |-?P|--_=>
 multimatch P with context[input_except ?mr ?c ?sc ?n ?X ?i]=>
 let HC:=fresh "HClose47"in pose proof(input_close mr c sc n X i ltac:(lia))as HC;
 unfold input_cell in HC;sep_apply HC;clear HC end end.
repeat multimatch goal with |-?P|--?Q=>
 multimatch Q with context[output_done ?mr ?c ?sc ?n ?k ?A ?W ?lo ?hi]=>
 multimatch P with context[input_rows mr c sc n ?X]=>
 multimatch goal with H:rows_ok mr n k A W X lo hi|-_=>
 sep_apply(done_join_rows mr c sc n k A W lo hi X H)end end end end.
entailer_with ltac:(first[assumption|reflexivity|lia|ring|nia]).
Qed.
