From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From Qs8Model Require Import KernelModel NeonConstants NeonVectorFacts RvvFacts.
Local Open Scope Z_scope.
Ltac qs8_lanes := repeat match goal with
 | |- context [NeonLib.lane ?j (ngen ?n ?f)] => rewrite(qs8_ngen_lane n f j ltac:(lia))
 end.
Definition qs8_neon_acc (get:list Z->list Z) A B az bz sc oz :=
 n_vqsubq_s32
  (n_vreinterpretq_s32_f32
   (n_vaddq_f32
    (n_vmulq_f32 (n_vcvtq_f32_s32
     (n_vmull_s16 (get(n_vsubl_s8(n_vld1_s8 A)(n_vdup_n_s8 az)))
                  (get(n_vsubl_s8(n_vld1_s8 B)(n_vdup_n_s8 bz)))))
     (n_vdupq_n_f32 sc)) (n_vdupq_n_f32 qm_magic)))
  (n_vdupq_n_s32 (1262485504-oz)).
Definition qs8_neon_words A B az bz sc oz lo hi :=
 n_vmin_s8 (n_vmax_s8
  (n_vqmovn_s16(n_vqmovn_high_s32
    (n_vqmovn_s32(qs8_neon_acc n_vget_low_s16 A B az bz sc oz))
    (qs8_neon_acc n_vget_high_s16 A B az bz sc oz)))
  (n_vdup_n_s8 lo)) (n_vdup_n_s8 hi).
Lemma qs8_magic_bits : NeonLib.bits32 qm_magic=1262485504.
Proof. unfold qm_magic. apply bits32_of32. unfold M32;lia. Qed.
Lemma qs8_acc_lane : forall get off A B az bz sc oz j,
 (forall X i,0<=i<4 ->NeonLib.lane i(get X)=NeonLib.lane(i+off)X) ->
 0<=off<=4 ->0<=j<4 ->
 (forall i,0<=i<8 ->-128<=Znth i A 0<128) ->
 (forall i,0<=i<8 ->-128<=Znth i B 0<128) ->
 -128<=az<128 ->-128<=bz<128 ->-32768<=oz<=32767 ->
 NeonLib.lane j(qs8_neon_acc get A B az bz sc oz)=
 NeonLib.w32(NeonLib.sat (-2147483648) 2147483647
   (NeonLib.s32(nl_fadd(nl_fmul(nl_scvtf(NeonLib.w32
     ((Znth(j+off) A 0-az)*(Znth(j+off) B 0-bz))))(NeonLib.bits32 sc))1262485504)
    -(1262485504-oz))).
Proof.
 intros get off A B az bz sc oz j Hg Ho Hj HA HB Haz Hbz Hoz.
 unfold qs8_neon_acc. rewrite qs8_reinterpret_computed.
 unfold n_vqsubq_s32,n_vdupq_n_s32,n_vaddq_f32,n_vmulq_f32,n_vcvtq_f32_s32,n_vmull_s16,
 NeonLib.map1,NeonLib.map2,NeonLib.rep,n_vdupq_n_f32.
 qs8_lanes.
 rewrite !Hg by lia.
 unfold n_vsubl_s8,n_vld1_s8,n_vdup_n_s8,NeonLib.map2,NeonLib.rep.
 qs8_lanes.
 unfold nl_subl_s8. rewrite !s8_w8 by (pose proof(HA(j+off) ltac:(lia));pose proof(HB(j+off) ltac:(lia));lia).
 rewrite !s16_w16 by (pose proof(HA(j+off) ltac:(lia));pose proof(HB(j+off) ltac:(lia));lia).
 rewrite (s32_w32 (1262485504-oz) ltac:(lia)). rewrite qs8_magic_bits. reflexivity.
Qed.
Print Assumptions qs8_acc_lane.
Lemma qs8_low_lane : forall X j,0<=j<4 ->NeonLib.lane j(n_vget_low_s16 X)=NeonLib.lane(j+0)X.
Proof. intros. unfold n_vget_low_s16. rewrite qs8_ngen_lane by assumption. rewrite Z.add_0_r;reflexivity. Qed.
Lemma qs8_high_lane : forall X j,0<=j<4 ->NeonLib.lane j(n_vget_high_s16 X)=NeonLib.lane(j+4)X.
Proof. intros. unfold n_vget_high_s16. apply qs8_ngen_lane;assumption. Qed.
Lemma qs8_neon_out_lane : forall A B az bz sc oz lo hi j,
 (forall i,0<=i<8 ->-128<=Znth i A 0<128) ->
 (forall i,0<=i<8 ->-128<=Znth i B 0<128) ->
 -128<=az<128 ->-128<=bz<128 ->-32768<=oz<=32767 ->
 -128<=lo<128 ->-128<=hi<128 ->0<=j<8 ->
 NeonLib.lane j(n_vst1_s8(qs8_neon_words A B az bz sc oz lo hi))=
 neon_byte (Znth j A 0)(Znth j B 0) az bz sc oz lo hi.
Proof.
 intros A B az bz sc oz lo hi j HA HB Haz Hbz Hoz Hlo Hhi Hj.
 unfold qs8_neon_words,n_vst1_s8,n_vmin_s8,n_vmax_s8,n_vdup_n_s8,NeonLib.map2,NeonLib.rep.
 do 5 (rewrite(qs8_ngen_lane 8 _ j Hj)).
 rewrite qs8_smin,qs8_smax. rewrite (s8_w8 lo Hlo),(s8_w8 hi Hhi).
 unfold n_vqmovn_s16,NeonLib.map1,n_vqmovn_high_s32.
 do 2 (rewrite(qs8_ngen_lane 8 _ j Hj)).
 destruct(j <? 4) eqn:E.
 - apply Z.ltb_lt in E. unfold n_vqmovn_s32,NeonLib.map1.
   rewrite(qs8_ngen_lane 4 _ j ltac:(lia)).
   rewrite (qs8_acc_lane n_vget_low_s16 0 A B az bz sc oz j qs8_low_lane ltac:(lia) ltac:(lia) HA HB Haz Hbz Hoz).
   replace (j+0) with j by lia. unfold neon_byte;cbv zeta;reflexivity.
 - apply Z.ltb_ge in E.
   rewrite (qs8_acc_lane n_vget_high_s16 4 A B az bz sc oz (j-4) qs8_high_lane ltac:(lia) ltac:(lia) HA HB Haz Hbz Hoz).
   replace(j-4+4) with j by lia. unfold neon_byte;cbv zeta;reflexivity.
Qed.
Print Assumptions qs8_neon_out_lane.
Lemma qs8_neon_words_length : forall A B az bz sc oz lo hi,
 Zlength(qs8_neon_words A B az bz sc oz lo hi)=8.
Proof. intros. apply qs8_ngen_length;lia. Qed.
Lemma qs8_min_word_range : forall a b,0<=a<256 ->0<=b<256 ->0<=nl_smin8 a b<256.
Proof. intros. unfold nl_smin8. destruct(NeonLib.s8 b <? NeonLib.s8 a);assumption. Qed.
Lemma qs8_max_word_range : forall a b,0<=a<256 ->0<=b<256 ->0<=nl_smax8 a b<256.
Proof. intros. unfold nl_smax8. destruct(NeonLib.s8 a <? NeonLib.s8 b);assumption. Qed.
Lemma qs8_neon_words_range : forall A B az bz sc oz lo hi,
 Forall(fun v=>0<=v<256)(qs8_neon_words A B az bz sc oz lo hi).
Proof.
 intros. unfold qs8_neon_words,n_vmin_s8,NeonLib.map2.
 apply qs8_ngen_forall. intros j Hj.
 unfold n_vmax_s8,n_vdup_n_s8,NeonLib.map2,NeonLib.rep.
 do 3 (rewrite(qs8_ngen_lane 8 _ j Hj)).
 apply qs8_min_word_range;[apply qs8_max_word_range|apply w8_range];[|apply w8_range].
 unfold n_vqmovn_s16,NeonLib.map1. rewrite(qs8_ngen_lane 8 _ j Hj).
 unfold nl_qmovn_s16. apply w8_range.
Qed.
Print Assumptions qs8_neon_words_range.
