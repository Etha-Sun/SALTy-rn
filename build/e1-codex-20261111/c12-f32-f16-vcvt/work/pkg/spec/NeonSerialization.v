From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From C12 Require Import NeonPacket NeonBridge NeonPayloadRaw NeonTail.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Lemma c12_bytes4 : forall v,bytes_of 32 4 v=
 [v mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256].
Proof.
 intro v;unfold bytes_of,ngen.
 change ([(v/1) mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256]=
 [v mod 256;(v/256) mod 256;(v/65536) mod 256;(v/16777216) mod 256]).
 rewrite Z.div_1_r;reflexivity.
Qed.
Lemma c12_reinterpret_low_word : forall W,
 lane 0 (n_vreinterpret_u32_u16 W)=regbits 16 W mod 4294967296.
Proof.
 intro W;unfold n_vreinterpret_u32_u16,regcast,regsplit,lane.
 rewrite Znth_ngen by lia.
 change ((regbits 16 W/1) mod 4294967296=regbits 16 W mod 4294967296).
 rewrite Z.div_1_r;reflexivity.
Qed.
Lemma c12_vec16_Forall : forall W,Zlength W=4 ->c12_vec16 W ->
 Forall (fun x=>0<=x<65536) W.
Proof.
 intros W HL H;apply Forall_forall;intros x HX;apply In_nth with (d:=0) in HX.
 destruct HX as [i [Hi E]];subst x.
 specialize (H (Z.of_nat i) ltac:(rewrite Zlength_correct in HL;lia)).
 unfold lane,Znth in H;rewrite Nat2Z.id in H;exact H.
Qed.
Lemma c12_store32_two_shorts : forall W,Zlength W=4 ->c12_vec16 W ->
 n_vst1_lane_u32 (n_vreinterpret_u32_u16 W) 0=
 bytes_of 16 2 (lane 0 W)++bytes_of 16 2 (lane 1 W).
Proof.
 intros W HL HW.
 pose proof (c12_vec16_Forall W HL HW) as HF.
 pose proof (regbits_lane 16 W 0 ltac:(lia) HF ltac:(lia)) as E0.
 pose proof (regbits_lane 16 W 1 ltac:(lia) HF ltac:(lia)) as E1.
 change (Znth 0 W 0=(regbits 16 W/1) mod 65536) in E0.
 change (Znth 1 W 0=(regbits 16 W/65536) mod 65536) in E1.
 rewrite Z.div_1_r in E0.
 unfold n_vst1_lane_u32;rewrite c12_reinterpret_low_word,c12_bytes4,!c12_bytes2.
 unfold lane;rewrite E0,E1;cbn [app].
 repeat match goal with |- @eq (list Z) (_::_) (_::_) => apply f_equal2 end.
 all: try reflexivity;Z.to_euclidean_division_equations;lia.
Qed.
Lemma c12_store16_lane0 : forall W,n_vst1_lane_u16 W 0=bytes_of 16 2 (lane 0 W).
Proof. reflexivity. Qed.
Lemma c12_store16_after_ext : forall W T,
 n_vst1_lane_u16 (n_vext_u16 W T 2) 0=bytes_of 16 2 (lane 2 W).
Proof.
 intros W T;unfold n_vst1_lane_u16,n_vext_u16,lane;rewrite Znth_ngen by lia;reflexivity.
Qed.
Print Assumptions c12_store32_two_shorts.
Print Assumptions c12_store16_after_ext.
Lemma c12_words4_expand : forall W,Zlength W=4 ->
 W=[lane 0 W;lane 1 W;lane 2 W;lane 3 W].
Proof.
 intros W HL;destruct W as [|a [|b [|c [|d T]]]];
 try (rewrite Zlength_correct in HL;cbn in HL;lia).
 assert (HT:length T=0%nat) by (rewrite Zlength_correct in HL;cbn in HL;lia).
 apply length_zero_iff_nil in HT;subst T;reflexivity.
Qed.
Lemma c12_prefix_word1 : forall W,Zlength W=4 ->sublist 0 1 W=[lane 0 W].
Proof. intros W HL;rewrite (c12_words4_expand W HL) at 1;reflexivity. Qed.
Lemma c12_prefix_word2 : forall W,Zlength W=4 ->sublist 0 2 W=[lane 0 W;lane 1 W].
Proof. intros W HL;rewrite (c12_words4_expand W HL) at 1;reflexivity. Qed.
Lemma c12_prefix_word3 : forall W,Zlength W=4 ->sublist 0 3 W=[lane 0 W;lane 1 W;lane 2 W].
Proof. intros W HL;rewrite (c12_words4_expand W HL) at 1;reflexivity. Qed.
Lemma c12_serialized_prefix1 : forall W,Zlength W=4 ->
 n_vst1_lane_u16 W 0=c12_encode16 (sublist 0 1 W).
Proof.
 intros W HL;rewrite c12_prefix_word1 by exact HL.
 cbn [c12_encode16];rewrite app_nil_r;reflexivity.
Qed.
Lemma c12_serialized_prefix2 : forall W,Zlength W=4 ->c12_vec16 W ->
 n_vst1_lane_u32 (n_vreinterpret_u32_u16 W) 0=c12_encode16 (sublist 0 2 W).
Proof.
 intros W HL HW;rewrite c12_prefix_word2 by exact HL.
 cbn [c12_encode16];rewrite app_nil_r;apply c12_store32_two_shorts;assumption.
Qed.
Lemma c12_serialized_prefix3 : forall W T,Zlength W=4 ->c12_vec16 W ->
 n_vst1_lane_u32 (n_vreinterpret_u32_u16 W) 0++n_vst1_lane_u16 (n_vext_u16 W T 2) 0=
 c12_encode16 (sublist 0 3 W).
Proof.
 intros W T HL HW;rewrite c12_prefix_word3 by exact HL.
 cbn [c12_encode16];rewrite app_nil_r,c12_store32_two_shorts,c12_store16_after_ext by assumption.
 rewrite app_assoc;reflexivity.
Qed.
Lemma c12_prefix_vec16_Forall : forall W r,Zlength W=4 ->c12_vec16 W ->0<=r<=4 ->
 Forall (fun x=>0<=x<65536) (sublist 0 r W).
Proof.
 intros W r HL HW Hr;apply Forall_forall;intros x Hx;apply In_nth with (d:=0) in Hx.
 destruct Hx as [i [Hi E]];subst x.
 assert (Hj:0<=Z.of_nat i<r) by (rewrite sublist_length in Hi by lia;lia).
 specialize (HW (Z.of_nat i) ltac:(lia)).
 replace (nth i (sublist 0 r W) 0) with (Znth (Z.of_nat i) (sublist 0 r W) 0)
  by (unfold Znth;rewrite Nat2Z.id;reflexivity).
 rewrite Znth_sublist0 by lia;exact HW.
Qed.
Print Assumptions c12_serialized_prefix3.
Print Assumptions c12_prefix_vec16_Forall.
