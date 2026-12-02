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


Require Import C03IgemmNew.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.GroupCount C03Msg35Support.AddressGroups C03Msg35Support.SingleGroup C03Msg35Support.MappingCongruence.
Lemma proof_of_test_neon_partial_solve_wit_88 : C03IgemmNew.unit_goal.test_neon_partial_solve_wit_88.
Proof. unfold C03IgemmNew.unit_goal.test_neon_partial_solve_wit_88,C03IgemmNew.unit_goal.test_neon_partial_solve_wit_88_aux;intro HUnused;clear HUnused;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected_cc;
try(pose proof(group_count_positive N KS KC ltac:(lia)ltac:(lia)ltac:(lia))as HGroups);
try(pose proof(group_bias_bounds N nc KS KC ltac:(lia)ltac:(lia)ltac:(lia))as HBias);
try(pose proof(group_pair_bounds N nc KS KC p k ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as HPair);try(cbn zeta in HPair;destruct HPair as[HPairLo HPairHi]);
repeat multimatch goal with |-?P |-- ?Q=>multimatch Q with context[selected_address ?e ?z ?off]=>
 let HH:=fresh in assert(HH:selected_address e z off=e)by(unfold selected_address;destruct(Z.eq_dec e z);congruence);progress rewrite HH in * end end;
try(pose proof(group_single_bounds N nc KS KC p k ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia)ltac:(lia))as HSingle);
qcp_zero_normalize;repeat rewrite Z.sub_0_r in *;
repeat multimatch goal with |-?L |-- ?R=>multimatch R with context[store_ptr ?p ?v]=>multimatch L with context[store_ptr p ?w]=>let HH:=fresh in assert(HH:v=w)by(ring_simplify;lia);progress rewrite HH end end end;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
structural_checked.
Qed.
