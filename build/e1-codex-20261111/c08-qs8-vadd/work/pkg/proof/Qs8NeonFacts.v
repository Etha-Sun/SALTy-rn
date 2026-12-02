From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C08 Require Import Qs8Spec Qs8Neon FixedBridge RvvChunk.
Open Scope Z_scope.

Lemma neon_acc_lane : forall azp bzp am bm a b,
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 -128 <= a <= 127 -> -128 <= b <= 127 ->
 nl_mla32 (nl_mul32 (nl_movl_s16 (nl_subl_s8 (w8 a) (w8 azp))) (w32 am))
   (nl_movl_s16 (nl_subl_s8 (w8 b) (w8 bzp))) (w32 bm) =
 qs8_acc azp bzp am bm a b.
Proof.
 intros azp bzp am bm a b Haz Hbz Ha Hb.
 unfold nl_subl_s8, nl_movl_s16.
 rewrite !s8_w8 by lia. rewrite !s16_w16 by lia.
 unfold nl_mla32, nl_mul32, w32, qs8_acc, RvvModel.u32.
 repeat rewrite Z.mul_mod_idemp_l by lia.
 repeat rewrite Z.mul_mod_idemp_r by lia.
 rewrite Z.add_mod_idemp_l by lia.
 rewrite (Z.add_mod ((a-azp)*am) ((b-bzp) mod 4294967296 * (bm mod 4294967296))) by lia.
 rewrite Z.mul_mod_idemp_l, Z.mul_mod_idemp_r by lia.
 rewrite <- Z.add_mod by lia. reflexivity.
Qed.

Lemma neon_smax_signed : forall a b,
 s8 (nl_smax8 a b) = Z.max (s8 a) (s8 b).
Proof. intros; unfold nl_smax8; destruct (Z.ltb_spec (s8 a) (s8 b)); rewrite ?Z.max_l, ?Z.max_r by lia; reflexivity. Qed.
Lemma neon_smin_signed : forall a b,
 s8 (nl_smin8 a b) = Z.min (s8 a) (s8 b).
Proof. intros; unfold nl_smin8; destruct (Z.ltb_spec (s8 b) (s8 a)); rewrite ?Z.min_l, ?Z.min_r by lia; reflexivity. Qed.

Lemma neon_finish_math : forall acc sh ozp omin omax,
 0 <= acc < 4294967296 -> 1 <= sh <= 30 ->
 -32768 <= ozp <= 32767 -> -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 s8 (nl_smin8
   (nl_smax8 (nl_qmovn_s16 (nl_qadd_s16 (nl_qmovn_s32 (nl_rshl32 acc (w32 (-sh)))) (w16 ozp))) (w8 omin)) (w8 omax)) =
 Z.min omax (Z.max omin (RvvModel.clampZ (-128) 127
  (RvvModel.clampZ (-32768) 32767 (RvvModel.clampZ (-32768) 32767
   ((RvvModel.s32 acc + 2^(sh-1))/2^sh)+ozp)))).
Proof.
 intros acc sh ozp omin omax Ha Hs Hz Hmin Hmax.
 rewrite neon_smin_signed, neon_smax_signed, !s8_w8 by lia.
 unfold nl_qmovn_s16, nl_qadd_s16, nl_qmovn_s32.
 rewrite s8_w8 by (unfold sat; lia).
 rewrite !s16_w16 by (unfold sat; lia).
 unfold nl_rshl32.
 assert (E : s8 (w8 (w32 (-sh))) = -sh).
 { unfold w32. rewrite mod_neg by lia.
   unfold w8. rewrite Z.add_mod by lia.
   change (s8 (((-sh) mod 256 + 0) mod 256) = -sh).
   rewrite Z.add_0_r, Z.mod_mod by lia.
   change (s8 (w8 (-sh)) = -sh). apply s8_w8; lia. }
 rewrite E.
 assert (F : (0 <=? -sh) = false) by (apply Z.leb_gt; lia).
 rewrite F. replace (- -sh) with sh by ring. replace (- -sh-1) with (sh-1) by ring.
 rewrite Z.shiftr_div_pow2 by lia.
 rewrite s32_w32 by (apply rounded_s32_bound; [apply s32_range; lia|lia]).
 unfold RvvModel.s32. rewrite Z.mod_small by lia.
 unfold RvvModel.clampZ, sat.
 repeat rewrite (Z.min_comm 32767). rewrite (Z.min_comm 127).
 rewrite Z.min_comm with (n:=omax). rewrite Z.max_comm with (n:=omin). reflexivity.
Qed.
Print Assumptions neon_acc_lane.
Print Assumptions neon_finish_math.

Lemma qs8_neon_block8_nth : forall azp bzp am bm sh ozp omin omax A B j,
 0 <= j < 8 -> -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 -128 <= Znth j A 0 <= 127 -> -128 <= Znth j B 0 <= 127 ->
 s8 (Znth j (qs8_neon_block8 azp bzp am bm sh ozp omin omax A B) 0) =
 qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).
Proof.
 intros azp bzp am bm sh ozp omin omax A B j Hj Haz Hbz Hsh Hz Hmin Hmax HA HB.
 unfold qs8_neon_block8, n_vsubl_s8, n_vld1_s8, n_vdup_n_s8,
  n_vmlaq_s32, n_vmulq_s32, n_vmovl_s16, n_vget_low_s16, n_vget_high_s16,
  n_vdupq_n_s32, n_vqaddq_s16, n_vcombine_s16, n_vqmovn_s32, n_vrshlq_s32,
  n_vdupq_n_s16, n_vmin_s8, n_vmax_s8, n_vqmovn_s16, n_vget_low_s8,
  n_vdupq_n_s8, map1, map2, map3, rep, lane.
 destruct (Z_lt_ge_dec j 4);
 repeat first [rewrite Zlength_ngen by lia | rewrite Znth_ngen by lia |
   rewrite app_Znth1 by (rewrite Zlength_ngen by lia; lia) |
   rewrite app_Znth2 by (rewrite Zlength_ngen by lia; lia)];
 rewrite ?Zlength_ngen by lia;
 replace (j-4+4) with j by ring;
 rewrite neon_acc_lane by lia;
 rewrite neon_finish_math by
   (try (unfold qs8_acc,RvvModel.u32; apply Z.mod_pos_bound); lia);
 unfold qs8_lane; reflexivity.
Qed.
Print Assumptions qs8_neon_block8_nth.

Lemma qs8_neon_block8_as_vgen : forall azp bzp am bm sh ozp omin omax A B,
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 (forall j, 0 <= j < 8 -> -128 <= Znth j A 0 <= 127) ->
 (forall j, 0 <= j < 8 -> -128 <= Znth j B 0 <= 127) ->
 n_vst1_s8 (qs8_neon_block8 azp bzp am bm sh ozp omin omax A B) =
 RvvModel.vgen 8 (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)).
Proof.
 intros azp bzp am bm sh ozp omin omax A B Haz Hbz Hsh Hz Hmin Hmax HA HB.
 apply list_ext_Znth.
 - unfold n_vst1_s8; rewrite Zlength_ngen, RvvModel.Zlength_vgen by lia; reflexivity.
 - intros j Hj. unfold n_vst1_s8 in *.
   rewrite Zlength_ngen in Hj by lia.
   unfold lane. rewrite Znth_ngen, RvvModel.Znth_vgen by lia.
   apply qs8_neon_block8_nth; try apply HA; try apply HB; lia.
Qed.

Lemma neon_prefix_step8 : forall k na nb azp bzp am bm sh ozp omin omax A B,
 0 <= k -> k+8 <= na -> k+8 <= nb -> na = Zlength A -> nb = Zlength B ->
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 (forall j, 0 <= j < na -> -128 <= Znth j A 0 <= 127) ->
 (forall j, 0 <= j < nb -> -128 <= Znth j B 0 <= 127) ->
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 k A) (sublist 0 k B) ++
 n_vst1_s8 (qs8_neon_block8 azp bzp am bm sh ozp omin omax (win_get k 8 A) (win_get k 8 B)) =
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 (k+8) A) (sublist 0 (k+8) B).
Proof.
 intros k na nb azp bzp am bm sh ozp omin omax A B Hk Ha Hb EA EB Haz Hbz Hsh Hz Hmin Hmax RA RB.
 rewrite qs8_neon_block8_as_vgen by (try assumption;
   unfold win_get; intros; rewrite Znth_sublist by lia; first [apply RA|apply RB]; lia).
 unfold win_get.
 rewrite (qs8_vgen_window k 8 (k+8) (k+8)) by lia.
 rewrite (sublist_split 0 (k+8) k A), (sublist_split 0 (k+8) k B) by lia.
 symmetry. apply qs8_app. apply Nat2Z.inj.
 rewrite <- !Zlength_correct, !Zlength_sublist by lia. reflexivity.
Qed.
Print Assumptions qs8_neon_block8_as_vgen.
Print Assumptions neon_prefix_step8.

Lemma qs8_neon_block16_nth : forall azp bzp am bm sh ozp omin omax A B j,
 0 <= j < 16 -> 16 <= Zlength A -> 16 <= Zlength B ->
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 (forall i, 0 <= i < 16 -> -128 <= Znth i A 0 <= 127) ->
 (forall i, 0 <= i < 16 -> -128 <= Znth i B 0 <= 127) ->
 s8 (Znth j (qs8_neon_block16 azp bzp am bm sh ozp omin omax A B) 0) =
 qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).
Proof.
 intros azp bzp am bm sh ozp omin omax A B j Hj Hla Hlb Haz Hbz Hsh Hz Hmin Hmax RA RB.
 unfold qs8_neon_block16, qs8_neon_raw8, n_vsubl_s8, n_vld1_s8, n_vdup_n_s8,
  n_vmlaq_s32, n_vmulq_s32, n_vmovl_s16, n_vget_low_s16, n_vget_high_s16,
  n_vdupq_n_s32, n_vqaddq_s16, n_vcombine_s16, n_vqmovn_s32, n_vrshlq_s32,
  n_vdupq_n_s16, n_vminq_s8, n_vmaxq_s8, n_vqmovn_s16, n_vcombine_s8,
  n_vdupq_n_s8, map1, map2, map3, rep, lane, win_get.
 destruct (Z_lt_ge_dec j 8); [destruct (Z_lt_ge_dec j 4)|destruct (Z_lt_ge_dec j 12)];
 repeat first [rewrite Zlength_ngen by lia | rewrite Znth_ngen by lia |
   rewrite app_Znth1 by (rewrite Zlength_ngen by lia; lia) |
   rewrite app_Znth2 by (rewrite Zlength_ngen by lia; lia) |
   rewrite Znth_sublist by lia];
 repeat multimatch goal with |- context [Znth ?i A 0] =>
   assert_fails (constr_eq i j); replace i with j by ring end;
 repeat multimatch goal with |- context [Znth ?i B 0] =>
   assert_fails (constr_eq i j); replace i with j by ring end;
 rewrite neon_acc_lane by (try apply RA; try apply RB; lia);
 rewrite neon_finish_math by
   (try (unfold qs8_acc,RvvModel.u32; apply Z.mod_pos_bound); lia);
 unfold qs8_lane; reflexivity.
Qed.
Print Assumptions qs8_neon_block16_nth.

Lemma qs8_neon_block16_as_vgen : forall azp bzp am bm sh ozp omin omax A B,
 16 <= Zlength A -> 16 <= Zlength B ->
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 (forall j, 0 <= j < 16 -> -128 <= Znth j A 0 <= 127) ->
 (forall j, 0 <= j < 16 -> -128 <= Znth j B 0 <= 127) ->
 n_vst1q_s8 (qs8_neon_block16 azp bzp am bm sh ozp omin omax A B) =
 RvvModel.vgen 16 (fun j => qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0)).
Proof.
 intros azp bzp am bm sh ozp omin omax A B Hla Hlb Haz Hbz Hsh Hz Hmin Hmax HA HB.
 apply list_ext_Znth.
 - unfold n_vst1q_s8; rewrite Zlength_ngen, RvvModel.Zlength_vgen by lia; reflexivity.
 - intros j Hj. unfold n_vst1q_s8 in *.
   rewrite Zlength_ngen in Hj by lia.
   unfold lane. rewrite Znth_ngen, RvvModel.Znth_vgen by lia.
   apply qs8_neon_block16_nth; try apply HA; try apply HB; lia.
Qed.

Lemma neon_prefix_step16 : forall k na nb azp bzp am bm sh ozp omin omax A B,
 0 <= k -> k+16 <= na -> k+16 <= nb -> na = Zlength A -> nb = Zlength B ->
 -128 <= azp <= 127 -> -128 <= bzp <= 127 ->
 1 <= sh <= 30 -> -32768 <= ozp <= 32767 ->
 -128 <= omin <= 127 -> -128 <= omax <= 127 ->
 (forall j, 0 <= j < na -> -128 <= Znth j A 0 <= 127) ->
 (forall j, 0 <= j < nb -> -128 <= Znth j B 0 <= 127) ->
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 k A) (sublist 0 k B) ++
 n_vst1q_s8 (qs8_neon_block16 azp bzp am bm sh ozp omin omax (win_get k 16 A) (win_get k 16 B)) =
 qs8_list azp bzp am bm sh ozp omin omax (sublist 0 (k+16) A) (sublist 0 (k+16) B).
Proof.
 intros k na nb azp bzp am bm sh ozp omin omax A B Hk Ha Hb EA EB Haz Hbz Hsh Hz Hmin Hmax RA RB.
 rewrite qs8_neon_block16_as_vgen by (try assumption; try (unfold win_get; rewrite Zlength_sublist by lia; lia);
   unfold win_get; intros; rewrite Znth_sublist by lia; first [apply RA|apply RB]; lia).
 unfold win_get.
 rewrite (qs8_vgen_window k 16 (k+16) (k+16)) by lia.
 rewrite (sublist_split 0 (k+16) k A), (sublist_split 0 (k+16) k B) by lia.
 symmetry. apply qs8_app. apply Nat2Z.inj.
 rewrite <- !Zlength_correct, !Zlength_sublist by lia. reflexivity.
Qed.
Print Assumptions qs8_neon_block16_as_vgen.
Print Assumptions neon_prefix_step16.


Lemma win_get_nested : forall k m i n (A : list Z),
 0 <= k -> 0 <= m -> k+m <= Zlength A ->
 0 <= i -> 0 <= n -> i+n <= m ->
 win_get i n (win_get k m A) = win_get (k+i) n A.
Proof.
 intros k m i n A Hk Hm HA Hi Hn Hin.
 apply list_ext_Znth.
 - unfold win_get. rewrite !Zlength_sublist by (rewrite ?Zlength_sublist; lia). ring.
 - intros j Hj. unfold win_get in *.
   rewrite !Zlength_sublist in Hj by (rewrite ?Zlength_sublist; lia).
   rewrite !Znth_sublist by (rewrite ?Zlength_sublist; lia).
   f_equal. ring.
Qed.
Print Assumptions win_get_nested.
