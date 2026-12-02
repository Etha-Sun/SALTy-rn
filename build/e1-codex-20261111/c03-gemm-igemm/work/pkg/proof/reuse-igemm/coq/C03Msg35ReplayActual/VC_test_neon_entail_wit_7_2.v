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


Require Import C03Msg35Alias04.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.Math C03Msg35Support.MappingCongruence.
Require Import C03Msg35Alias04.unit_goal C03Msg29bNeonAddress.AddressEq.
Lemma proof_of_test_neon_entail_wit_7_2 : C03Msg35Alias04.unit_goal.test_neon_entail_wit_7_2.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_entail_wit_7_2;lazymatch goal with |-or _ _=>left|_=>idtac end;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected_cc;
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end;repeat rewrite selected_zero in *;repeat rewrite selected_no_offset in *;
repeat multimatch goal with H : Znth ?j ?es 0 = ?z |- _=>progress rewrite H in * end;
qcp_zero_normalize;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
repeat match goal with |- _ |-- (@exp ?T ?Q)=>Exists (_:T)end;
first[structural_checked|entailer_with ltac:(first[assumption|reflexivity|congruence|lia])].
Qed.
