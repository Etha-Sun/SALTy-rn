From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Export NeonStoreBridge OutputProgress.
Local Open Scope Z_scope.
Lemma dw_neon_block_step : forall F P W D pixel base lo hi O ST R0 R1 R2 R3,
 n_vfmaq_f32_rel(nb_load F(dw_weights D+16*base))
  (nb_load F(dw_input_row P D pixel 0+4*base))(nb_load F(dw_weights D+16*base+16))R0 ->
 n_vmulq_f32_rel(nb_load F(dw_input_row P D pixel 1+4*base))
  (nb_load F(dw_weights D+16*base+32))R1 ->
 n_vfmaq_f32_rel R0(nb_load F(dw_input_row P D pixel 2+4*base))
  (nb_load F(dw_weights D+16*base+48))R2 ->
 n_vaddq_f32_rel R2 R1 R3 ->base mod 4=0 ->0<=base ->0<=pixel<dw_width D ->base+4<=dw_channels D ->
 dw_result_related W D O(dw_A_progress F P D pixel base lo hi O)ST ->
 dw_result_related W D O(dw_A_progress F P D pixel(base+4)lo hi O)
  (dw_write_span ST(dw_output_at D pixel+4*base)
   (n_vst1q_f32(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi)))).
Proof.
 intros F P W D pixel base lo hi O ST R0 R1 R2 R3 H0 H1 H2 H3 Hmod Hbase Hpixel Hend Hr.
 unfold dw_A_progress.
 rewrite(dw_A_channels_step F P D pixel base 4 lo hi(dw_A_pixels F P D pixel lo hi O))by lia.
 rewrite(dw_map_seq_add fp32(fun c=>dw_a_value F P D pixel c lo hi)(Z.to_nat 4)(Z.to_nat base)).
 rewrite Z2Nat.id by lia.
 eapply dw_related_span.
 - eapply dw_neon_store4_observed;eauto.
 - exact Hr.
 - intros i Hi.
   change(0<=i<4)in Hi. unfold dw_written.
   unfold dw_width in Hpixel. unfold dw_channels in Hend.
   exists pixel,(base+i). repeat split;try assumption;try lia.
Qed.
Print Assumptions dw_neon_block_step.
