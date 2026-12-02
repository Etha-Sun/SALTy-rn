From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibV161Facts.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts.
From C17Word Require Import WordFacts.
From C17Step Require Import NeonStepFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c17_neon_one_step : forall F a b p S done n V,
 pw_input_map_valid F -> 1<=n -> 0<=done ->
 let A:=n_vld1_lane_u32(win_get 0 1(c17_input_values F(a+4*done)n))(n_tuple_get_uint32x2x2_t V 0)0 in
 let T:=n_tuple_set_uint32x2x2_t V A 0 in
 let B:=n_vld1_lane_u32(win_get 0 1(c17_input_values F(b+4*done)n))(n_tuple_get_uint32x2x2_t T 0)1 in
 c17_output_write(pw_pair_run done F a b p S)(p+8*done)2
 (n_vst1_u32(n_tuple_get_uint32x2x2_t(n_tuple_set_uint32x2x2_t T B 0)0))=
 pw_pair_run(done+1)F a b p S.
Proof.
 intros F a b p S done n V Hv Hn Hd. cbv zeta.
 rewrite c17_neon_one_vector by assumption.
 rewrite c17_write_two,pw_pair_run_step by assumption. reflexivity.
Qed.
Print Assumptions c17_neon_one_step.
