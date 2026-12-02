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


Require Import C03Msg35Alias04.unit_goal C03IgemmNew.Layouts C03IgemmActual.Tactics C03IgemmSupport.ZeroNormalize C03Msg29bNeonAddress.AddressEq C03Msg35Support.ExtraTactics C03Msg35Support.WeightBounds C03Msg35Support.TailGeneral.
Require Import C03Msg35Alias04.unit_goal C03Msg29bNeonAddress.AddressEq.
Lemma proof_of_test_neon_partial_solve_wit_180 : C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_180.
Proof. unfold C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_180,C03Msg35Alias04.unit_goal.test_neon_partial_solve_wit_180_aux;intro HUnused;clear HUnused;intros.
repeat multimatch goal with H : ?x = ?e |- _=>is_var x;let t:=type of x in constr_eq t Z;subst x end.
repeat rewrite sizeof_float in *;repeat rewrite sizeof_ptr in *;try(change Arch64.ptr_size_Z with 8 in *).
derive_entry_bounds;derive_read_width 0;derive_read_width 1;derive_read_width 2;normalize_selected;
repeat multimatch goal with HN:0< ?n, Hc:0< ?c,HC:?c<= ?n,Hks:8<= ?ks,Hkc:4<= ?kc, HE:0<= ?e < (?ks÷8), HQ:0<= ?q /\ ?q+?width<=(?kc÷4) /\ ?eq|-_=>
 fresh_fact(0<=(n-c)÷8*((ks÷8)*(kc÷4)+1)+1+e*(kc÷4)+q<(n+7)÷8*((ks÷8)*(kc÷4)+1))ltac:(apply group_weight_bounds;[exact(conj Hc HC)|clear-Hks;apply Z.quot_pos;lia|clear-Hkc;rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia|exact HE|clear-HQ;lia])end;
repeat multimatch goal with HN:0< ?n, Hc:0< ?c,HC:?c<= ?n,Hks:8<= ?ks,Hkc:4<= ?kc, HE:0<= ?e < (?ks÷8), HQ:0<= ?q /\ ?q+?width<=(?kc÷4) /\ ?eq|-_=>
 fresh_fact(0<=(n-c)÷8*((ks÷8)*(kc÷4)+1)+1+e*(kc÷4)+(q+1)<(n+7)÷8*((ks÷8)*(kc÷4)+1))ltac:(apply group_weight_bounds;[exact(conj Hc HC)|clear-Hks;apply Z.quot_pos;lia|clear-Hkc;rewrite Z.quot_div_nonneg by lia;apply Z.div_str_pos;lia|exact HE|clear-HQ;lia])end;
repeat multimatch goal with H:Z.land ?n 2<>0|-_=>fresh_fact(0<=4*(n÷4)/\4*(n÷4)+2<=n)ltac:(apply low_bit_two;lia)end;
repeat multimatch goal with H:Z.land ?n 1<>0|-_=>fresh_fact(0<=2*(n÷2)/\2*(n÷2)+1<=n)ltac:(apply low_bit_one;lia)end;
repeat multimatch goal with H:result_vec 4 ?n ?k ?col ?aa ?ww ?v ?lo ?hi|-_=>
 fresh_fact(result_vec 2 n k col aa ww (n_vget_low_f32 v)lo hi)ltac:(apply low_result_vec;exact H)end;
qcp_zero_normalize;try unfold UndefStructPredfloat32x4_t,UndefStructPredfloat32x2_t;normalize_register_fields.
entailer_with ltac:(first[assumption|reflexivity|congruence|nia]).
Qed.
