From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Export NeonProgress.
Import ListNotations. Local Open Scope Z_scope.
Lemma dw_A_span_step : forall F P W D pixel base count lo hi O ST values,
 0<=base ->0<=count ->0<=pixel<dw_width D ->base+count<=dw_channels D ->
 dw_result_related W D O(dw_A_progress F P D pixel base lo hi O)ST ->
 Forall2 dw_observe values(map(fun i=>dw_a_value F P D pixel(base+Z.of_nat i)lo hi)(seq 0(Z.to_nat count))) ->
 dw_result_related W D O(dw_A_progress F P D pixel(base+count)lo hi O)
 (dw_write_span ST(dw_output_at D pixel+4*base)values).
Proof.
 intros F P W D pixel base count lo hi O ST values Hb Hc Hp Hend Hr Hv.
 unfold dw_A_progress. rewrite dw_A_channels_step by lia.
 rewrite(dw_map_seq_add fp32(fun c=>dw_a_value F P D pixel c lo hi)(Z.to_nat count)(Z.to_nat base)).
 rewrite Z2Nat.id by lia. eapply dw_related_span;[exact Hv|exact Hr|].
 intros i Hi. rewrite Zlength_correct,length_map,seq_length,Z2Nat.id in Hi by lia.
 unfold dw_written. unfold dw_width in Hp;unfold dw_channels in Hend.
 exists pixel,(base+i). repeat split;try assumption;lia.
Qed.
Lemma dw_A_next_pixel : forall F P D pixel lo hi O,0<=pixel ->
 dw_A_progress F P D(pixel+1)0 lo hi O=dw_A_progress F P D pixel(dw_channels D)lo hi O.
Proof. intros. unfold dw_A_progress. change(dw_A_pixels F P D(pixel+1)lo hi O=dw_A_channels F P D pixel(dw_channels D)lo hi(dw_A_pixels F P D pixel lo hi O)).
 rewrite dw_A_pixels_step by lia. reflexivity. Qed.
Lemma nb_tail_store1 : forall V,n_vst1_lane_f32(n_vget_low_f32 V)0=[of32(lane 0 V)].
Proof. reflexivity. Qed.
Lemma nb_tail_store2 : forall V,n_vst1_f32(n_vget_low_f32 V)=[of32(lane 0 V);of32(lane 1 V)].
Proof. reflexivity. Qed.
Lemma nb_tail_store3 : forall O p V,
 dw_write_span(dw_write_span O p(n_vst1_f32(n_vget_low_f32 V)))(p+8)(n_vst1_lane_f32(n_vget_high_f32 V)0)=
 dw_write_span O p[of32(lane 0 V);of32(lane 1 V);of32(lane 2 V)].
Proof. intros. change(dw_output_put(dw_output_put(dw_output_put O p(of32(lane 0 V)))(p+4)(of32(lane 1 V)))(p+8)(of32(lane 2 V))=
 dw_output_put(dw_output_put(dw_output_put O p(of32(lane 0 V)))(p+4)(of32(lane 1 V)))(p+4+4)(of32(lane 2 V))).
 replace(p+4+4)with(p+8)by lia. reflexivity. Qed.
Print Assumptions dw_A_span_step.
Lemma dw_A_finish_span : forall F P W D pixel base count lo hi O ST values,
 0<=base ->0<=count ->0<=pixel<dw_width D ->base+count=dw_channels D ->
 dw_result_related W D O(dw_A_progress F P D pixel base lo hi O)ST ->
 Forall2 dw_observe values(map(fun i=>dw_a_value F P D pixel(base+Z.of_nat i)lo hi)(seq 0(Z.to_nat count))) ->
 dw_result_related W D O(dw_A_progress F P D(pixel+1)0 lo hi O)
 (dw_write_span ST(dw_output_at D pixel+4*base)values).
Proof. intros. rewrite dw_A_next_pixel by lia.
 rewrite <-H2. eapply dw_A_span_step;eauto;lia. Qed.
