From Coq Require Import ZArith List Lia Bool Reals.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN Binary.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C12 Require Import BlockModels KernelModel Packet NeonBridge NeonPacket NanBridge BitArithmetic.
Import ListNotations.
Local Open Scope Z_scope.
Definition c12_half_bits (f:Z):Z :=NeonLib.w16
 (Z.land (NeonLib.w16 f) 4095+Z.land (NeonLib.w16 (Z.shiftr f 13)) 31744).
Definition c12_sign_half (b:Z):Z :=Z.land (NeonLib.w16 (Z.shiftr b 16)) 32768.
Definition c12_observed_half (b f:Z):Z :=Z.lor
 (if NeonLib.isnan b then 32256 else c12_half_bits f) (c12_sign_half b).
Lemma c12_and_full16 : forall x,Z.land 65535 (NeonLib.w16 x)=NeonLib.w16 x.
Proof.
 intro x;rewrite Z.land_comm. change 65535 with (Z.ones 16).
 rewrite Z.land_ones by lia;unfold NeonLib.w16;change (2^16) with 65536;rewrite Z.mod_mod by lia;reflexivity.
Qed.
Lemma c12_abs_gt_nan : forall b,(2139095040 <? NeonLib.nl_fabs b)=NeonLib.isnan b.
Proof.
 intro b;unfold NeonLib.nl_fabs;change 2147483647 with (Z.ones 31);rewrite Z.land_ones by lia.
 change (2^31) with 2147483648;symmetry;apply c12_nan_bits_link.
Qed.
Lemma c12_arm_block_scalar : forall b,
 hd 0 (a_block4 [b;0;0;0])=c12_observed_half b (c12_arm_core_bits b).
Proof.
 intro b;unfold a_block4.
 unfold n_vabsq_f32,n_vcgtq_u32,n_vmaxq_u32,n_vandq_u32,n_vaddq_u32,n_vdupq_n_u32,
 n_vaddq_f32,n_vmulq_f32,n_vand_u16,n_vshrn_n_u32,n_vmovn_u32,n_vorr_u16,n_vbsl_u16,n_vadd_u16,
 map1,map2,map3,rep.
 repeat progress (unfold NeonLib.lane;repeat first [rewrite c12_hd_ngen4 |rewrite Znth_ngen by lia |
 rewrite c12_Znth_repeat4 by lia |rewrite Znth0_cons];cbv beta zeta).
 change (Positional.Znth 0 [b;0;0;0] 0) with b.
 change (NeonLib.w32 125829120) with 125829120.
 change (NeonLib.w32 2139095040) with 2139095040.
 change (NeonLib.w32 1073741824) with 1073741824.
 fold (c12_bias_bits b);fold (c12_arm_core_bits b).
 rewrite c12_abs_gt_nan;unfold c12_observed_half,c12_half_bits,c12_sign_half.
 destruct (NeonLib.isnan b).
 - change (NeonLib.w16 4294967295) with 65535.
   change (Z.land 65535 32256) with 32256.
   change (Z.lxor 65535 65535) with 0.
   rewrite ?Z.land_0_l,?Z.lor_0_r;reflexivity.
 - change (NeonLib.w16 0) with 0.
   rewrite ?Z.land_0_l;change (Z.lxor 0 65535) with 65535.
   rewrite ?Z.lor_0_l,?c12_and_full16;reflexivity.
Qed.
Print Assumptions c12_arm_block_scalar.
Lemma c12_u32_land_exp : forall z,
 RvvModel.u32 (Z.land (RvvModel.u32 z) 2139095040)=Z.land (RvvModel.u32 z) 2139095040.
Proof.
 intro z;unfold RvvModel.u32 at 1;apply Z.mod_small;apply land_range32;[unfold RvvModel.u32;apply Z.mod_pos_bound|];lia.
Qed.
Lemma c12_rvv_core_range : forall b,0<=c12_rvv_core_bits b<4294967296.
Proof.
 intro b;unfold c12_rvv_core_bits,rv_ffma.
 apply NeonLib.bits32_range.
Qed.
Lemma c12_rvv_block_scalar : forall b,0<=b<4294967296 ->
 hd 0 (b_block 1 [b])=Z.lor (c12_half_bits (c12_rvv_core_bits b)) (c12_sign_half b).
Proof.
 intros b Hb;unfold b_block;c12_unfold_vectors.
 repeat progress c12_lane_normalize.
 change (Positional.Znth 0 [b] 0) with b.
 unfold rv_add32,rv_and32.
 change (RvvModel.u32 2139095040) with 2139095040.
 change (RvvModel.u32 1073741824) with 1073741824.
 rewrite c12_u32_land_exp.
 fold (NeonLib.nl_fabs b);fold (c12_bias_bits b);fold (c12_rvv_core_bits b).
 assert (EB:RvvModel.u32 b=b) by (unfold RvvModel.u32;apply Z.mod_small;exact Hb).
 assert (EC:RvvModel.u32 (c12_rvv_core_bits b)=c12_rvv_core_bits b)
  by (unfold RvvModel.u32 at 1;apply Z.mod_small;apply c12_rvv_core_range).
 change (Z.lor
    (RvvModel.u16 (Z.land (RvvModel.u16 (Z.shiftr (RvvModel.u32 (c12_rvv_core_bits b)) 0)) 4095+
      Z.land (RvvModel.u16 (Z.shiftr (RvvModel.u32 (c12_rvv_core_bits b)) 13)) 31744))
    (Z.land (RvvModel.u16 (Z.shiftr (RvvModel.u32 b) 16)) 32768)=
    Z.lor (c12_half_bits (c12_rvv_core_bits b)) (c12_sign_half b)).
 rewrite !EC,EB,Z.shiftr_0_r. reflexivity.
Qed.
Theorem c12_blocks_equivalent : forall b,0<=b<4294967296 -> NeonLib.isnan b=false ->
 hd 0 (a_block4 [b;0;0;0])=hd 0 (b_block 1 [b]).
Proof.
 intros b Hb N;rewrite c12_arm_block_scalar,c12_rvv_block_scalar by exact Hb.
 unfold c12_observed_half;rewrite N.
 rewrite c12_core_bits_equivalence by assumption;reflexivity.
Qed.
Theorem c12_models_equivalent : forall F,c12_no_nan F -> c12_amap F=c12_bmap F.
Proof.
 intros F H;unfold c12_amap,c12_bmap;apply map_ext_in;intros f Hin.
 apply c12_blocks_equivalent.
 - pose proof (NeonLib.bits32_range f) as B;unfold NeonLib.bits32,NeonLib.M32 in B;exact B.
 - apply (proj1 (Forall_forall _ _) H f Hin).
Qed.
Print Assumptions c12_rvv_block_scalar.
Print Assumptions c12_blocks_equivalent.
Print Assumptions c12_models_equivalent.
