From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib NeonLibFacts.
From Dwconv Require Export NeonLaneBridge ArrayLanes.
From Dwconv Require Import Schedules.
Local Open Scope Z_scope.
Lemma nb_bin_lane : forall n f A B j,0<=j<n ->
 lane j(map2 n f A B)=f(lane j A)(lane j B).
Proof. intros. unfold map2,lane. rewrite Znth_ngen by lia. reflexivity. Qed.
Lemma nb_dup_lane : forall v j,0<=j<4 ->lane j(n_vdupq_n_f32 v)=bits32 v.
Proof. intros. unfold lane,n_vdupq_n_f32,rep. rewrite Znth_ngen by lia;reflexivity. Qed.
Lemma nb_mul_choice_lane : forall A B R,n_vmulq_f32_rel A B R ->forall j,0<=j<4 ->
 lane j R=nl_fmul(lane j A)(lane j B) \/lane j R=nl_fmul(lane j B)(lane j A).
Proof.
 intros A B R H j Hj. apply n_vmulq_f32_rel_iff in H.
 destruct H as[HR|HR];subst R;unfold n_vmulq_f32;rewrite nb_bin_lane by lia;auto.
Qed.
Lemma nb_add_choice_lane : forall A B R,n_vaddq_f32_rel A B R ->forall j,0<=j<4 ->
 lane j R=nl_fadd(lane j A)(lane j B) \/lane j R=nl_fadd(lane j B)(lane j A).
Proof.
 intros A B R H j Hj. apply n_vaddq_f32_rel_iff in H.
 destruct H as[HR|HR];subst R;unfold n_vaddq_f32;rewrite nb_bin_lane by lia;auto.
Qed.
Definition nb_load F p:=n_vld1q_f32(win_get 0 4(dw_span F p 4)).
Lemma nb_register_schedule : forall F bp i0 k0 i1 k1 i2 k2 lo hi R0 R1 R2 R3,
 n_vfmaq_f32_rel(nb_load F bp)(nb_load F i0)(nb_load F k0)R0 ->
 n_vmulq_f32_rel(nb_load F i1)(nb_load F k1)R1 ->
 n_vfmaq_f32_rel R0(nb_load F i2)(nb_load F k2)R2 ->
 n_vaddq_f32_rel R2 R1 R3 ->forall j,0<=j<4 ->
 nb_range(lane j(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi))) /\
 nb_class(lane j(n_vminq_f32(n_vmaxq_f32 R3(n_vdupq_n_f32 lo))(n_vdupq_n_f32 hi)))
 (neon_lane(bits_of_fp32(dw_get F(bp+4*j)))
 (bits_of_fp32(dw_get F(i0+4*j)))(bits_of_fp32(dw_get F(k0+4*j)))
 (bits_of_fp32(dw_get F(i1+4*j)))(bits_of_fp32(dw_get F(k1+4*j)))
 (bits_of_fp32(dw_get F(i2+4*j)))(bits_of_fp32(dw_get F(k2+4*j)))
 (bits32 lo)(bits32 hi)).
Proof.
 intros F bp i0 k0 i1 k1 i2 k2 lo hi R0 R1 R2 R3 H0 H1 H2 H3 j Hj.
 apply n_vfmaq_f32_rel_iff in H0,H2. destruct H0 as[HL0 H0];destruct H2 as[HL2 H2].
 specialize(H0 j Hj);specialize(H2 j Hj).
 pose proof(nb_mul_choice_lane _ _ _ H1 j Hj)as HM.
 pose proof(nb_add_choice_lane _ _ _ H3 j Hj)as HA.
 unfold nb_load in H0,H2,HM.
 repeat rewrite dw_neon_load_lane in H0 by lia.
 repeat rewrite dw_neon_load_lane in H2 by lia.
 repeat rewrite dw_neon_load_lane in HM by lia.
 unfold n_vminq_f32,n_vmaxq_f32.
 rewrite !nb_bin_lane by lia. rewrite !nb_dup_lane by lia.
 assert(HB0:nb_range(lane j R0))by(destruct H0 as[H|H];rewrite H;nb_range_auto).
 assert(HB1:nb_range(lane j R1))by(destruct HM as[H|H];rewrite H;nb_range_auto).
 assert(HB2:nb_range(lane j R2))by(destruct H2 as[H|H];rewrite H;nb_range_auto).
 assert(HB3:nb_range(lane j R3))by(destruct HA as[H|H];rewrite H;nb_range_auto).
 split;[nb_range_auto|].
 eapply neon_lane_choices;try exact H0;try exact HM;try exact H2;try exact HA;apply bits32_range.
Qed.
Print Assumptions nb_register_schedule.
