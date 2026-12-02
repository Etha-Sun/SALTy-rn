Require Import C03Msg29bNeonAddress.AddressEq.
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


Require Import C03IgemmActual.unit_goal C03IgemmActual.Tactics C03IgemmActual.Layouts.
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


Require Import C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03IgemmSupport.MixedViews.
Require Import C03Msg35Alias04.unit_goal C03IgemmNew.Layouts.
Ltac pure_checked ::= unfold derivable1,andp,coq_prop;intros;repeat first[assumption|reflexivity|apply conj];first[lia|nia].
Ltac mixed_views := repeat first[
 multimatch goal with |- ?P |-- ?Q =>
  multimatch Q with context[FloatArray.mixed_full ?p ?n (some_pre ?l ?u)] =>
   multimatch P with context[FloatArray.full p ?m l] =>
    sep_apply (full_undef_as_mixed p m u n l ltac:(lia) ltac:(lia)) end end end
 |multimatch goal with |- ?P |-- ?Q =>
   multimatch P with context[FloatArray.mixed_full ?p ?n (some_pre ?l ?u)] =>
    multimatch Q with context[FloatArray.full p ?m l] =>
     sep_apply (mixed_as_full_undef p m u n l ltac:(lia) ltac:(lia)) end end end].

Require Import C03Msg35Alias04.unit_goal C03Msg29bNeonAddress.AddressEq.
Lemma proof_of_test_neon_partial_solve_wit_71 : C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_71.
Proof.  unfold C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_71,C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_71_aux;intro Hpartial;clear Hpartial;intros;intros;subst;repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t in *;repeat rewrite FloatArray.undef_full_empty in *;repeat rewrite UIntArray.undef_full_empty in *;normalize_register_fields;qcp_zero_normalize;mixed_views;structural_checked.  Qed.
Set Printing All.
Print Assumptions proof_of_test_neon_partial_solve_wit_71.
