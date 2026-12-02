From Coq Require Import ZArith List Lia Reals Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import Numeric BlockModels Literals NeonPacket NeonPayload KernelModel Packet.
Import ListNotations.
Local Open Scope Z_scope.
Definition c12_neon_pack (X V:list Z):list Z :=
 let A:=n_vabsq_f32 X in
 let ex:=n_vand_u16 (n_vshrn_n_u32 V 13) (repeat 31744 4) in
 let mt:=n_vand_u16 (n_vmovn_u32 V) (repeat 4095 4) in
 let sg:=n_vand_u16 (n_vshrn_n_u32 X 16) (repeat 32768 4) in
 let nm:=n_vmovn_u32 (n_vcgtq_u32 A (n_vdupq_n_u32 2139095040)) in
 n_vorr_u16 (n_vbsl_u16 nm (repeat 32256 4) (n_vadd_u16 mt ex)) sg.
Lemma c12_neon_pack_vec16 : forall X V,c12_vec16 (c12_neon_pack X V).
Proof.
 intros X V. unfold c12_neon_pack;cbv beta zeta.
 apply c12_vorr_vec16.
 - apply c12_vbsl_vec16.
   + apply c12_vmovn_vec16.
   + apply c12_repeat_vec16;lia.
   + apply c12_vadd_vec16.
 - apply c12_vand_vec16;[apply c12_vshrn_vec16|apply c12_repeat_vec16;lia].
Qed.
Lemma c12_neon_pack_length : forall X V,Zlength (c12_neon_pack X V)=4.
Proof. intros;unfold c12_neon_pack,n_vorr_u16,map2;apply Zlength_ngen;lia. Qed.
Lemma c12_neon_pack_actual : forall X V,
 Zlength X=4 ->c12_vec32 X ->Zlength V=4 ->c12_vec32 V ->
 c12_actual_neon_pack X V=c12_neon_pack X V.
Proof.
 intros X V LX HX LV HV. unfold c12_actual_neon_pack,n_vreinterpretq_u32_f32.
 rewrite (c12_reinterpret32 X LX HX),(c12_reinterpret32 V LV HV).
 rewrite (c12_reinterpret32 (n_vabsq_f32 X) (c12_vabs_length X) (c12_vabs_vec32 X)).
 change (n_vget_low_u16 (n_vdupq_n_u16 32256)) with (repeat 32256 4).
 change (n_vget_low_u16 (n_vdupq_n_u16 4095)) with (repeat 4095 4).
 change (n_vget_low_u16 (n_vdupq_n_u16 31744)) with (repeat 31744 4).
 change (n_vget_low_u16 (n_vdupq_n_u16 32768)) with (repeat 32768 4).
 change (n_vst1_u16 (c12_neon_pack X V)=c12_neon_pack X V).
 apply c12_vst1_u16_id;[apply c12_neon_pack_length|apply c12_neon_pack_vec16].
Qed.
Definition c12_neon_core (X:list Z):list Z := n_vaddq_f32
 (n_vmulq_f32 (n_vmulq_f32 (n_vabsq_f32 X) (repeat 2004877312 4)) (repeat 142606336 4))
 (c12_neon_bias (n_vabsq_f32 X)).
Lemma c12_ablock_core : forall X,a_block4 X=c12_neon_pack X (c12_neon_core X).
Proof. reflexivity. Qed.
Lemma c12_repeat_vec32 : forall c,0<=c<4294967296 ->c12_vec32 (repeat c 4).
Proof.
 intros c H. change (repeat c 4) with (rep 4 c).
 intros j Hj;unfold rep,lane;rewrite Znth_ngen by lia;exact H.
Qed.
Lemma c12_neon_core_vec32 : forall X,c12_vec32 (c12_neon_core X).
Proof.
 intro X;unfold c12_neon_core.
 apply c12_vadd_vec32;[|apply c12_vbias_vec32].
 apply c12_vmul_vec32;[|apply c12_repeat_vec32;lia].
 apply c12_vmul_vec32;[apply c12_vabs_vec32|apply c12_repeat_vec32;lia].
Qed.
Lemma c12_neon_core_length : forall X,Zlength (c12_neon_core X)=4.
Proof. intros;unfold c12_neon_core;apply c12_vadd_length. Qed.
Lemma c12_neon_core_rel : forall X R2 R3 R4,
 n_vmulq_f32_rel (n_vabsq_f32 X) (n_vdupq_n_f32 (fp32_of_real (5192296858534827628530496329220096.0)%R)) R2 ->
 n_vmulq_f32_rel R2 (n_vdupq_n_f32 (fp32_of_real (7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R)) R3 ->
 n_vaddq_f32_rel R3 (n_vreinterpretq_f32_u32 (c12_neon_bias (n_vreinterpretq_u32_f32 (n_vabsq_f32 X)))) R4 ->
 R4=c12_neon_core X.
Proof.
 intros X R2 R3 R4 H2 H3 H4.
 rewrite f16_scale_hi_decimal in H2. rewrite c12_scale_lo_scientific in H3.
 apply c12_vmul_const_rel in H2;[|vm_compute;reflexivity].
 apply c12_vmul_const_rel in H3;[|vm_compute;reflexivity].
 change (n_vdupq_n_f32 f16_scale_hi) with (repeat 2004877312 4) in H2.
 change (n_vdupq_n_f32 f16_scale_lo) with (repeat 142606336 4) in H3.
 subst R2 R3.
 unfold n_vreinterpretq_u32_f32,n_vreinterpretq_f32_u32 in H4.
 rewrite (c12_reinterpret32 (n_vabsq_f32 X) (c12_vabs_length X) (c12_vabs_vec32 X)) in H4.
 rewrite (c12_reinterpret32 (c12_neon_bias (n_vabsq_f32 X)) (c12_vbias_length _) (c12_vbias_vec32 _)) in H4.
 apply c12_vadd_nonnan_rel in H4.
 - exact H4.
 - intros j Hj. exact (c12_vbias_nonnan (n_vabsq_f32 X) j Hj).
Qed.
Print Assumptions c12_neon_pack_actual.
Print Assumptions c12_neon_core_rel.

Lemma c12_hd_ngen4 : forall (g:Z->Z),hd 0 (ngen 4 g)=g 0.
Proof. reflexivity. Qed.
Lemma c12_Znth_repeat4 : forall c j,0<=j<4 ->Znth j (repeat c 4) 0=c.
Proof. intros c j H;unfold Znth;apply nth_repeat_lt;lia. Qed.
Lemma c12_ablock_pointwise : forall X j,0<=j<4 ->
 Znth j (a_block4 X) 0=hd 0 (a_block4 [Znth j X 0;0;0;0]).
Proof.
 intros X j Hj. unfold a_block4.
 unfold n_vabsq_f32,n_vcgtq_u32,n_vmaxq_u32,n_vandq_u32,n_vaddq_u32,n_vdupq_n_u32,
 n_vaddq_f32,n_vmulq_f32,n_vand_u16,n_vshrn_n_u32,n_vmovn_u32,n_vorr_u16,n_vbsl_u16,n_vadd_u16,
 map1,map2,map3,rep.
 repeat progress (unfold lane;repeat first [rewrite c12_hd_ngen4 |rewrite Znth_ngen by lia |
 rewrite c12_Znth_repeat4 by lia |rewrite Znth0_cons];cbv beta zeta).
 reflexivity.
Qed.
Lemma c12_ablock_length : forall X,Zlength (a_block4 X)=4.
Proof. intro X;rewrite c12_ablock_core;apply c12_neon_pack_length. Qed.
Lemma c12_mixed_load_length : forall idx F R,
 n_vld1q_f32_mix_rel idx (some_pre F 3) R ->Zlength R=4.
Proof.
 intros idx F R H. unfold n_vld1q_f32_mix_rel,relb_ld1q_mix in H.
 apply andb_true_iff in H;destruct H as [H _];apply Z.eqb_eq;exact H.
Qed.
Lemma c12_mixed_load_vec32 : forall idx F R,
 n_vld1q_f32_mix_rel idx (some_pre F 3) R ->c12_vec32 R.
Proof.
 intros idx F R H j Hj. unfold n_vld1q_f32_mix_rel,relb_ld1q_mix in H.
 apply andb_true_iff in H;destruct H as [_ H]. rewrite NeonLibFacts.forall_lanes_iff in H.
 specialize (H j Hj). apply andb_true_iff in H;destruct H as [H _].
 apply andb_true_iff in H;destruct H as [L U];apply Z.leb_le in L;apply Z.ltb_lt in U;split;assumption.
Qed.
Print Assumptions c12_ablock_pointwise.
Print Assumptions c12_mixed_load_vec32.
Lemma c12_mixed_active_lane : forall idx F R j,
 0<=idx ->0<=j<4 ->idx+j<Zlength F ->
 n_vld1q_f32_mix_rel idx (some_pre F 3) R ->
 Znth j R 0=bits_of_fp32 (Znth (idx+j) F (fp32_of_bits 0)).
Proof.
 intros idx F R j Hi Hj Hn H.
 apply (ld1q_f32_mix_lane idx (some_pre F 3) R j (Znth (idx+j) F (fp32_of_bits 0)) Hj) in H.
 - exact H.
 - rewrite (Znth_some_pre F 3 (Zlength F) (idx+j) (fp32_of_bits 0)) by lia.
   assert (E:(idx+j <? Zlength F)=true) by (apply Z.ltb_lt;lia).
   rewrite E;reflexivity.
Qed.
Lemma c12_amap_length : forall F,Zlength (c12_amap F)=Zlength F.
Proof. intros;unfold c12_amap;rewrite !Zlength_correct,length_map;reflexivity. Qed.
Lemma c12_ablock_mixed_prefix : forall idx r F R,
 0<=idx ->0<=r<=4 ->idx+r<=Zlength F ->
 n_vld1q_f32_mix_rel idx (some_pre F 3) R ->
 sublist 0 r (a_block4 R)=c12_amap (sublist idx (idx+r) F).
Proof.
 intros idx r F R Hi Hr Hn HL. apply list_ext_Znth.
 - rewrite Zlength_sublist by (rewrite c12_ablock_length;lia).
   rewrite c12_amap_length,Zlength_sublist by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj by (rewrite c12_ablock_length;lia).
   rewrite Znth_sublist0 by lia. rewrite c12_ablock_pointwise by lia.
   unfold c12_amap.
   rewrite (c12_Znth_map _ _ _ _ (fp32_of_bits 0)) by (rewrite Zlength_sublist;lia).
   rewrite Znth_sublist by lia. cbn beta.
   replace (j+idx) with (idx+j) by lia.
   rewrite (c12_mixed_active_lane idx F R j) by (assumption || lia).
   reflexivity.
Qed.
Lemma c12_ablock_mixed_full : forall idx F R,
 0<=idx ->idx+4<=Zlength F ->
 n_vld1q_f32_mix_rel idx (some_pre F 3) R ->
 a_block4 R=c12_amap (sublist idx (idx+4) F).
Proof.
 intros idx F R Hi Hn HL. pose proof (c12_ablock_mixed_prefix idx 4 F R ltac:(lia) ltac:(lia) ltac:(lia) HL) as E.
 rewrite (sublist_self (a_block4 R) 4) in E by (symmetry;apply c12_ablock_length);exact E.
Qed.
Lemma c12_amap_split : forall F k i,0<=k<=i ->i<=Zlength F ->
 c12_amap (sublist 0 k F)++c12_amap (sublist k i F)=c12_amap (sublist 0 i F).
Proof. intros;unfold c12_amap;rewrite <- map_app;rewrite <- (sublist_split 0 i k F) by lia;reflexivity. Qed.
Print Assumptions c12_ablock_mixed_full.
Print Assumptions c12_amap_split.
Lemma c12_neon_packet_prefix : forall idx r F X R2 R3 R4,
 0<=idx ->0<=r<=4 ->idx+r<=Zlength F ->
 n_vld1q_f32_mix_rel idx (some_pre F 3) X ->
 n_vmulq_f32_rel (n_vabsq_f32 X) (n_vdupq_n_f32 (fp32_of_real (5192296858534827628530496329220096.0)%R)) R2 ->
 n_vmulq_f32_rel R2 (n_vdupq_n_f32 (fp32_of_real (7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R)) R3 ->
 n_vaddq_f32_rel R3 (n_vreinterpretq_f32_u32 (c12_neon_bias (n_vreinterpretq_u32_f32 (n_vabsq_f32 X)))) R4 ->
 sublist 0 r (c12_actual_neon_pack X R4)=c12_amap (sublist idx (idx+r) F).
Proof.
 intros idx r F X R2 R3 R4 Hi Hr Hn HL H2 H3 H4.
 pose proof (c12_neon_core_rel X R2 R3 R4 H2 H3 H4) as E.
 rewrite E.
 rewrite (c12_neon_pack_actual X (c12_neon_core X)
  (c12_mixed_load_length idx F X HL) (c12_mixed_load_vec32 idx F X HL)
  (c12_neon_core_length X) (c12_neon_core_vec32 X)).
 rewrite <- c12_ablock_core. apply c12_ablock_mixed_prefix;assumption.
Qed.
Lemma c12_neon_packet_full : forall idx F X R2 R3 R4,
 0<=idx ->idx+4<=Zlength F ->
 n_vld1q_f32_mix_rel idx (some_pre F 3) X ->
 n_vmulq_f32_rel (n_vabsq_f32 X) (n_vdupq_n_f32 (fp32_of_real (5192296858534827628530496329220096.0)%R)) R2 ->
 n_vmulq_f32_rel R2 (n_vdupq_n_f32 (fp32_of_real (7.7037197775489434122239117703397092741524065928615527809597551822662353515625e-34)%R)) R3 ->
 n_vaddq_f32_rel R3 (n_vreinterpretq_f32_u32 (c12_neon_bias (n_vreinterpretq_u32_f32 (n_vabsq_f32 X)))) R4 ->
 c12_actual_neon_pack X R4=c12_amap (sublist idx (idx+4) F).
Proof.
 intros idx F X R2 R3 R4 Hi Hn HL H2 H3 H4.
 pose proof (c12_neon_packet_prefix idx 4 F X R2 R3 R4 Hi ltac:(lia) Hn HL H2 H3 H4) as E.
 rewrite (sublist_self (c12_actual_neon_pack X R4) 4) in E.
 - exact E.
 - symmetry;unfold c12_actual_neon_pack,n_vst1_u16;apply Zlength_ngen;lia.
Qed.
Print Assumptions c12_neon_packet_prefix.
Print Assumptions c12_neon_packet_full.
