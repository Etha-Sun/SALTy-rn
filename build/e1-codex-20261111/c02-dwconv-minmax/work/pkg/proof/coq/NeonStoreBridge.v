From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Export NeonRegisterBridge NeonBlockModel.
From Dwconv Require Import Schedules.
Import ListNotations. Local Open Scope Z_scope.
Lemma dw_neon_word_observed : forall F P D pixel base lo hi R0 R1 R2 R3,
 n_vfmaq_f32_rel(nb_load F(dw_weights D+16*base))
  (nb_load F(dw_input_row P D pixel 0+4*base))(nb_load F(dw_weights D+16*base+16))R0 ->
 n_vmulq_f32_rel(nb_load F(dw_input_row P D pixel 1+4*base))
  (nb_load F(dw_weights D+16*base+32))R1 ->
 n_vfmaq_f32_rel R0(nb_load F(dw_input_row P D pixel 2+4*base))
  (nb_load F(dw_weights D+16*base+48))R2 ->
 n_vaddq_f32_rel R2 R1 R3 ->base mod 4=0 ->forall j,0<=j<4 ->
 dw_observe(of32(lane j(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi))))
 (dw_a_value F P D pixel(base+j)lo hi).
Proof.
 intros F P D pixel base lo hi R0 R1 R2 R3 H0 H1 H2 H3 Hbase j Hj.
 pose proof(nb_register_schedule F(dw_weights D+16*base)
  (dw_input_row P D pixel 0+4*base)(dw_weights D+16*base+16)
  (dw_input_row P D pixel 1+4*base)(dw_weights D+16*base+32)
  (dw_input_row P D pixel 2+4*base)(dw_weights D+16*base+48)
  lo hi R0 R1 R2 R3 H0 H1 H2 H3 j Hj)as[Hrange Hclass].
 unfold dw_a_value. rewrite dw_neon_lane_at by assumption.
 apply nb_class_observed;[exact Hrange| |exact Hclass].
 unfold neon_lane. nb_range_auto.
Qed.
Lemma nb_store4_values : forall V,n_vst1q_f32 V=
 [of32(lane 0 V);of32(lane 1 V);of32(lane 2 V);of32(lane 3 V)].
Proof. reflexivity. Qed.
Lemma dw_neon_store4_observed : forall F P D pixel base lo hi R0 R1 R2 R3,
 n_vfmaq_f32_rel(nb_load F(dw_weights D+16*base))
  (nb_load F(dw_input_row P D pixel 0+4*base))(nb_load F(dw_weights D+16*base+16))R0 ->
 n_vmulq_f32_rel(nb_load F(dw_input_row P D pixel 1+4*base))
  (nb_load F(dw_weights D+16*base+32))R1 ->
 n_vfmaq_f32_rel R0(nb_load F(dw_input_row P D pixel 2+4*base))
  (nb_load F(dw_weights D+16*base+48))R2 ->
 n_vaddq_f32_rel R2 R1 R3 ->base mod 4=0 ->
 Forall2 dw_observe
 (n_vst1q_f32(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi)))
 (map(fun i=>dw_a_value F P D pixel(base+Z.of_nat i)lo hi)(seq 0 4)).
Proof.
 intros. rewrite nb_store4_values. cbn[seq map].
 do 4(constructor;[eapply dw_neon_word_observed with(R0:=R0)(R1:=R1)(R2:=R2)(R3:=R3);eauto;lia|]).
 constructor.
Qed.
Print Assumptions dw_neon_store4_observed.
