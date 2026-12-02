From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import NeonPayload NeonPayload8.
Local Open Scope Z_scope.
Lemma c12_actual_pack4_length : forall X V,Zlength (c12_actual_neon_pack X V)=4.
Proof. intros;unfold c12_actual_neon_pack,n_vst1_u16;apply Zlength_ngen;lia. Qed.
Lemma c12_actual_pack8_length : forall X0 X1 V0 V1,Zlength (c12_actual_neon_pack8 X0 X1 V0 V1)=8.
Proof. intros;unfold c12_actual_neon_pack8,n_vst1q_u16;apply Zlength_ngen;lia. Qed.
Ltac c12_unfold_half_vectors :=
 unfold c12_actual_neon_pack8,c12_actual_neon_pack,
 n_vst1q_u16,n_vst1_u16,n_vorrq_u16,n_vandq_u16,n_vbslq_u16,n_vaddq_u16,
 n_vorr_u16,n_vand_u16,n_vbsl_u16,n_vadd_u16,n_vcombine_u16,n_vdupq_n_u16,n_vget_low_u16,
 map2,map3,rep.
Lemma c12_actual_pack8_split : forall X0 X1 V0 V1,
 c12_actual_neon_pack8 X0 X1 V0 V1=
 c12_actual_neon_pack X0 V0++c12_actual_neon_pack X1 V1.
Proof.
 intros X0 X1 V0 V1;apply list_ext_Znth.
 - rewrite Zlength_app,c12_actual_pack8_length,!c12_actual_pack4_length;lia.
 - intros j Hj. rewrite c12_actual_pack8_length in Hj.
   destruct (Z_lt_ge_dec j 4) as [L|L].
   + rewrite app_Znth1 by (rewrite c12_actual_pack4_length;lia).
     assert (E:(j <? 4)=true) by (apply Z.ltb_lt;lia).
     c12_unfold_half_vectors.
     repeat progress (unfold lane;repeat rewrite Znth_ngen by lia;cbv beta zeta;
       rewrite ?Z.add_0_r;rewrite ?E).
     reflexivity.
   + rewrite app_Znth2 by (rewrite c12_actual_pack4_length;lia).
     rewrite c12_actual_pack4_length.
     assert (E:(j <? 4)=false) by (apply Z.ltb_ge;lia).
     c12_unfold_half_vectors.
     repeat progress (unfold lane;repeat rewrite Znth_ngen by lia;cbv beta zeta;
       rewrite ?Z.add_0_r;rewrite ?E).
     reflexivity.
Qed.
Print Assumptions c12_actual_pack8_split.
