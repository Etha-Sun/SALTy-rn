From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibV161Facts.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts.
From C17Word Require Import WordFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c17_neon_two_step : forall F a b p S done n V,
 pw_input_map_valid F -> 2<=n -> 0<=done ->
 let R:=n_vld2_lane_u32(win_get 0 2(c17_input_values F(b+4*done)n))
  (n_vld2_lane_u32(win_get 0 2(c17_input_values F(a+4*done)n))V 0)1 in
 c17_output_write(c17_output_write(pw_pair_run done F a b p S)
 (p+8*done) 2 (n_vst1_u32(n_tuple_get_uint32x2x2_t R 0)))
 (p+8*done+8) 2 (n_vst1_u32(n_tuple_get_uint32x2x2_t R 1))=
 pw_pair_run(done+2)F a b p S.
Proof.
 intros F a b p S done n V Hv Hn Hd. cbv zeta.
 rewrite !c17_neon_pair_vector by assumption.
 change(c17_output_write(c17_output_write(pw_pair_run done F a b p S)
 (p+8*done) 2 [pw_get F(a+4*done);pw_get F(b+4*done)])
 (p+8*done+8)2[pw_get F(a+4*done+4);pw_get F(b+4*done+4)]=pw_pair_run(done+2)F a b p S).
 rewrite !c17_write_two.
 replace(done+2)with(done+1+1)by ring.
 rewrite !pw_pair_run_step by lia.
 replace(p+8*done+8)with(p+8*(done+1))by ring.
 replace(a+4*done+4)with(a+4*(done+1))by ring.
 replace(b+4*done+4)with(b+4*(done+1))by ring.
 reflexivity.
Qed.
Lemma c17_neon_one_vector : forall F a b n V,
 pw_input_map_valid F -> 1<=n ->
 let A:=n_vld1_lane_u32(win_get 0 1(c17_input_values F a n))(n_tuple_get_uint32x2x2_t V 0)0 in
 let T:=n_tuple_set_uint32x2x2_t V A 0 in
 let B:=n_vld1_lane_u32(win_get 0 1(c17_input_values F b n))(n_tuple_get_uint32x2x2_t T 0)1 in
 n_vst1_u32(n_tuple_get_uint32x2x2_t(n_tuple_set_uint32x2x2_t T B 0)0)=[pw_get F a;pw_get F b].
Proof.
 intros F a b n V Hv Hn. cbv zeta.
 change([w32(lane 0(win_get 0 1(c17_input_values F a n)));w32(lane 0(win_get 0 1(c17_input_values F b n)))]=[pw_get F a;pw_get F b]).
 rewrite !c17_window_lane by lia.
 replace(a+4*0)with a by ring. replace(b+4*0)with b by ring.
 rewrite !c17_get_w32 by assumption. reflexivity.
Qed.
Print Assumptions c17_neon_two_step.
Print Assumptions c17_neon_one_vector.
