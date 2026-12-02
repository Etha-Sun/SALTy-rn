From Coq Require Import ZArith List Lia.
From compcert.lib Require Import Coqlib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import ByteViews NeonVectorFacts RvvFacts.
Local Open Scope Z_scope.
Lemma qs8_mask_div : forall x b c,0<b ->0<c ->
 ((x mod (b*256*c))/b) mod 256=(x/b) mod 256.
Proof.
 intros x b c Hb Hc. pose proof(Z.div_mod x (b*256*c) ltac:(nia)) as H.
 replace (x/b) with ((x mod (b*256*c)+(256*c*(x/(b*256*c)))*b)/b) by (f_equal;nia).
 rewrite Z.div_add by lia.
 replace (256*c*(x/(b*256*c))) with ((c*(x/(b*256*c)))*256) by ring.
 rewrite Z.mod_add by lia. reflexivity.
Qed.
Lemma qs8_mask32_byte : forall x j,0<=j<4 ->
 ((x mod 4294967296)/2^(8*j)) mod 256=(x/2^(8*j)) mod 256.
Proof.
 intros x j Hj. assert(C:j=0\/j=1\/j=2\/j=3) by lia.
 destruct C as [E|[E|[E|E]]];subst j.
 - exact(qs8_mask_div x 1 16777216 ltac:(lia) ltac:(lia)).
 - exact(qs8_mask_div x 256 65536 ltac:(lia) ltac:(lia)).
 - exact(qs8_mask_div x 65536 256 ltac:(lia) ltac:(lia)).
 - exact(qs8_mask_div x 16777216 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma qs8_mask16_byte : forall x j,0<=j<2 ->
 ((x mod 65536)/2^(8*j)) mod 256=(x/2^(8*j)) mod 256.
Proof.
 intros x j Hj. assert(C:j=0\/j=1) by lia. destruct C as [E|E];subst j.
 - exact(qs8_mask_div x 1 256 ltac:(lia) ltac:(lia)).
 - exact(qs8_mask_div x 256 1 ltac:(lia) ltac:(lia)).
Qed.
Lemma qs8_signed_byte_read : forall v,0<=v<256 ->signed_last_nbits v 8=NeonLib.s8 v.
Proof.
 intros v Hv. unfold signed_last_nbits,NeonLib.s8. change(2^8) with 256.
 change(2^(8-1)) with 128. rewrite Z.mod_small by assumption.
 destruct(zlt v 128);destruct(v <? 128)eqn:E;try reflexivity;
 [apply Z.ltb_ge in E|apply Z.ltb_lt in E];lia.
Qed.
Lemma qs8_store32_byte : forall W j,0<=j<4 ->
 NeonLib.lane j(n_vst1_lane_u32(n_vreinterpret_u32_s8 W)0)=
 (regbits 8 W/2^(8*j)) mod 256.
Proof.
 intros W j Hj. unfold n_vst1_lane_u32,bytes_of,n_vreinterpret_u32_s8,regcast,regsplit.
 rewrite(qs8_ngen_lane 4 _ j Hj). rewrite(qs8_ngen_lane 2 _ 0 ltac:(lia)).
 change(2^(32*0)) with 1. rewrite Z.div_1_r. change(2^32) with 4294967296.
 apply qs8_mask32_byte;assumption.
Qed.
Lemma qs8_store16_byte : forall W j,0<=j<2 ->
 NeonLib.lane j(n_vst1_lane_u16(n_vreinterpret_u16_s8 W)0)=
 (regbits 8 W/2^(8*j)) mod 256.
Proof.
 intros W j Hj. unfold n_vst1_lane_u16,bytes_of,n_vreinterpret_u16_s8,regcast,regsplit.
 rewrite(qs8_ngen_lane 2 _ j Hj). rewrite(qs8_ngen_lane 4 _ 0 ltac:(lia)).
 change(2^(16*0)) with 1. rewrite Z.div_1_r. change(2^16) with 65536.
 apply qs8_mask16_byte;assumption.
Qed.
Print Assumptions qs8_store32_byte.
Print Assumptions qs8_store16_byte.

Lemma qs8_store32_prefix : forall W,
 Zlength W=8 ->Forall(fun v=>0<=v<256)W ->
 signed_bytes(n_vst1_lane_u32(n_vreinterpret_u32_s8 W)0)=sublist 0 4(n_vst1_s8 W).
Proof.
 intros W HW Hr. apply list_ext_Znth.
 - unfold signed_bytes. rewrite Zlength_map_Z.
   change(4=Zlength(sublist 0 4(n_vst1_s8 W))).
   rewrite Zlength_sublist;[reflexivity|]. unfold n_vst1_s8. rewrite qs8_ngen_length by lia. lia.
 - intros j Hj. unfold signed_bytes in Hj. rewrite Zlength_map_Z in Hj. change(0<=j<4) in Hj.
   unfold signed_bytes. rewrite Znth_map_in by (change(0<=j<4);assumption).
   change(signed_last_nbits(NeonLib.lane j(n_vst1_lane_u32(n_vreinterpret_u32_s8 W)0))8=Znth j(sublist 0 4(n_vst1_s8 W))0).
   rewrite qs8_store32_byte by assumption.
   assert (Ebyte:(regbits 8 W/2^(8*j)) mod 256=Znth j W 0).
   { symmetry. exact(regbits_lane 8 W j ltac:(lia) Hr ltac:(lia)). }
   rewrite Ebyte.
   rewrite qs8_signed_byte_read by (apply Znth_range;auto;lia).
   rewrite Znth_sublist by lia. rewrite Z.add_0_r.
   unfold n_vst1_s8. change(NeonLib.s8(Znth j W 0)=NeonLib.lane j(ngen 8(fun i=>NeonLib.s8(NeonLib.lane i W)))).
   rewrite qs8_ngen_lane by lia. reflexivity.
Qed.
Print Assumptions qs8_store32_prefix.

Lemma qs8_store16_prefix : forall W,
 Zlength W=8 ->Forall(fun v=>0<=v<256)W ->
 signed_bytes(n_vst1_lane_u16(n_vreinterpret_u16_s8 W)0)=sublist 0 2(n_vst1_s8 W).
Proof.
 intros W HW Hr. apply list_ext_Znth.
 - unfold signed_bytes. rewrite Zlength_map_Z.
   change(2=Zlength(sublist 0 2(n_vst1_s8 W))).
   rewrite Zlength_sublist;[reflexivity|]. unfold n_vst1_s8. rewrite qs8_ngen_length by lia. lia.
 - intros j Hj. unfold signed_bytes in Hj. rewrite Zlength_map_Z in Hj. change(0<=j<2) in Hj.
   unfold signed_bytes. rewrite Znth_map_in by (change(0<=j<2);assumption).
   change(signed_last_nbits(NeonLib.lane j(n_vst1_lane_u16(n_vreinterpret_u16_s8 W)0))8=Znth j(sublist 0 2(n_vst1_s8 W))0).
   rewrite qs8_store16_byte by assumption.
   assert (Ebyte:(regbits 8 W/2^(8*j)) mod 256=Znth j W 0).
   { symmetry. exact(regbits_lane 8 W j ltac:(lia) Hr ltac:(lia)). }
   rewrite Ebyte.
   rewrite qs8_signed_byte_read by (apply Znth_range;auto;lia).
   rewrite Znth_sublist by lia. rewrite Z.add_0_r.
   unfold n_vst1_s8. change(NeonLib.s8(Znth j W 0)=NeonLib.lane j(ngen 8(fun i=>NeonLib.s8(NeonLib.lane i W)))).
   rewrite qs8_ngen_lane by lia. reflexivity.
Qed.
Print Assumptions qs8_store16_prefix.
Lemma qs8_store8_prefix : forall W,n_vst1_lane_s8 W 0=sublist 0 1(n_vst1_s8 W).
Proof. reflexivity. Qed.
Lemma qs8_ext_length : forall X Y shift,Zlength(n_vext_s8 X Y shift)=8.
Proof. intros. apply qs8_ngen_length;lia. Qed.
Lemma qs8_ext_range : forall W shift,
 Zlength W=8 ->Forall(fun v=>0<=v<256)W ->0<=shift<=8 ->
 Forall(fun v=>0<=v<256)(n_vext_s8 W W shift).
Proof.
 intros W shift HW HR HS. unfold n_vext_s8. apply qs8_ngen_forall. intros j Hj.
 destruct(j+shift <? 8)eqn:E;[apply Z.ltb_lt in E|apply Z.ltb_ge in E];
 unfold NeonLib.lane;apply Znth_range;auto;lia.
Qed.
Lemma qs8_ngen_nth : forall n (f:Z->Z) j,0<=j<n ->Znth j(ngen n f)0=f j.
Proof. exact qs8_ngen_lane. Qed.
Lemma qs8_ext_slice : forall W shift lo hi,
 0<=lo<=hi ->0<=shift ->hi+shift<=8 ->
 sublist lo hi(n_vst1_s8(n_vext_s8 W W shift))=
 sublist(lo+shift)(hi+shift)(n_vst1_s8 W).
Proof.
 intros W shift lo hi Hlh Hs Hhi. apply list_ext_Znth.
 - rewrite !Zlength_sublist;try lia;unfold n_vst1_s8;rewrite qs8_ngen_length by lia;lia.
 - intros j Hj. rewrite Zlength_sublist in Hj;[|unfold n_vst1_s8;rewrite qs8_ngen_length by lia;lia].
   rewrite !Znth_sublist by lia.
   unfold n_vst1_s8,n_vext_s8.
   rewrite(qs8_ngen_nth 8 _ (j+lo) ltac:(lia)).
   rewrite(qs8_ngen_lane 8 _ (j+lo) ltac:(lia)).
   rewrite(qs8_ngen_nth 8 _ (j+(lo+shift)) ltac:(lia)).
   assert(E:(j+lo+shift <? 8)=true) by (apply Z.ltb_lt;lia). rewrite E. f_equal;f_equal;lia.
Qed.
Print Assumptions qs8_ext_slice.
