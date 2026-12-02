From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibV161Facts.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c17_get_word : forall F p, pw_input_map_valid F -> pw_word(pw_get F p).
Proof.
 intros F p [_ H]. induction F as[|[q v]F IH].
 - unfold pw_get,pw_zero,pw_word;lia.
 - inversion H;subst. cbn[pw_get]. destruct(Z.eqb p q);[assumption|apply IH;assumption].
Qed.
Lemma c17_get_w32 : forall F p, pw_input_map_valid F -> w32(pw_get F p)=pw_get F p.
Proof. intros;unfold w32;apply Z.mod_small;apply c17_get_word;assumption. Qed.
Lemma c17_window_lane : forall F p n width j,
 0<=j<width -> width<=n ->
 lane j(win_get 0 width(c17_input_values F p n))=pw_get F(p+4*j).
Proof.
 intros F p n width j Hj Hwidth. unfold lane,win_get.
 rewrite Znth_sublist by lia. rewrite ?Z.add_0_l,?Z.add_0_r.
 rewrite c17_input_values_reference by lia. apply pw_read_values_nth;lia.
Qed.
Lemma c17_neon_bias_store : forall F p n out O,
 pw_input_map_valid F -> 2<=n ->
 c17_output_write O out 2(n_vst1_u32(n_vld1_u32(win_get 0 2(c17_input_values F p n))))=
 pw_write_pair O out(pw_get F p)(pw_get F(p+4)).
Proof.
 intros F p n out O Hv Hn.
 change(c17_output_write O out 2 [w32(lane 0(win_get 0 2(c17_input_values F p n)));w32(lane 1(win_get 0 2(c17_input_values F p n)))]=pw_write_pair O out(pw_get F p)(pw_get F(p+4))).
 rewrite !c17_window_lane by lia.
 replace(p+4*0)with p by ring. replace(p+4*1)with(p+4)by ring.
 rewrite !c17_get_w32 by assumption. apply c17_write_two.
Qed.
Lemma c17_neon_null_store : forall out O,
 c17_output_write O out 2(n_vst1_u32(n_vmov_n_u32 0))=pw_write_pair O out 0 0.
Proof. intros;apply c17_write_two. Qed.
Print Assumptions c17_get_word.
Print Assumptions c17_neon_bias_store.
Print Assumptions c17_neon_null_store.

Lemma c17_neon_pair_vector : forall F a b n V,
 pw_input_map_valid F -> 2<=n ->
 n_vld2_lane_u32(win_get 0 2(c17_input_values F b n))
  (n_vld2_lane_u32(win_get 0 2(c17_input_values F a n))V 0)1=
 [pw_get F a;pw_get F b;pw_get F(a+4);pw_get F(b+4)].
Proof.
 intros F a b n V Hv Hn.
 change([w32(lane 0(win_get 0 2(c17_input_values F a n)));
 w32(lane 0(win_get 0 2(c17_input_values F b n)));
 w32(lane 1(win_get 0 2(c17_input_values F a n)));
 w32(lane 1(win_get 0 2(c17_input_values F b n)))]=[pw_get F a;pw_get F b;pw_get F(a+4);pw_get F(b+4)]).
 rewrite !c17_window_lane by lia.
 replace(a+4*0)with a by ring. replace(b+4*0)with b by ring.
 replace(a+4*1)with(a+4)by ring. replace(b+4*1)with(b+4)by ring.
 rewrite !c17_get_w32 by assumption. reflexivity.
Qed.
