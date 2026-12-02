From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts NeonLibLengths.
From VektoRvv Require Import RvvModel.
Require Import QuantizedModel CvtModel.
Import ListNotations.
Local Open Scope Z_scope.

Lemma clamp_sat : forall lo hi x, clampZ lo hi x = NeonLib.sat lo hi x.
Proof. intros. unfold clampZ, NeonLib.sat. rewrite Z.min_comm. reflexivity. Qed.
Lemma s16_encoded : forall x, RvvModel.s16 x = NeonLib.s16 (NeonLib.w16 x).
Proof. reflexivity. Qed.
Lemma s8_encoded : forall x, RvvModel.s8 x = NeonLib.s8 (NeonLib.w8 x).
Proof. reflexivity. Qed.
Lemma s16_pattern : forall x, 0<=x<65536 -> RvvModel.s16 x = NeonLib.s16 x.
Proof. intros. rewrite s16_encoded. unfold NeonLib.w16. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma signed8_identity : forall x, -128<=x<=127 -> RvvModel.s8 x = x.
Proof. intros. rewrite s8_encoded. apply s8_w8. lia. Qed.
Lemma neg_mod16 : forall x, u16 (0-u16 x) = NeonLib.w16 (-x).
Proof.
 intro x. unfold u16, NeonLib.w16.
 replace (-x) with (0-x) by ring.
 rewrite (Zminus_mod 0 (x mod 65536) 65536), (Zminus_mod 0 x 65536).
 rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma s8_pattern : forall x, 0<=x<256 -> RvvModel.s8 x = NeonLib.s8 x.
Proof. intros. rewrite s8_encoded. unfold NeonLib.w8. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma smul_encoded : forall a b, 0<=a<65536 ->
 rv_smul16 a b 0 = NeonLib.w16 (NeonLib.sat (-32768) 32767
   ((NeonLib.s16 a * NeonLib.s16 (NeonLib.w16 b)+16384)/32768)).
Proof.
 intros. unfold rv_smul16. rewrite rnu15_formula, clamp_sat, s16_pattern by lia.
 rewrite s16_encoded. reflexivity.
Qed.
Lemma add_encoded : forall a b, 0<=a<65536 ->
 u16 (clampZ (-32768) 32767 (RvvModel.s16 a + RvvModel.s16 b)) =
 NeonLib.nl_qadd_s16 a (NeonLib.w16 b).
Proof.
 intros. rewrite clamp_sat, s16_pattern by lia. rewrite s16_encoded. reflexivity.
Qed.
Lemma clip_encoded : forall a, 0<=a<65536 -> rv_clip16_8 a 0 2 = NeonLib.nl_qmovn_s16 a.
Proof.
 intros. unfold rv_clip16_8.
 change (u8 (clampZ (-128) 127 (RvvModel.s16 a)) = NeonLib.nl_qmovn_s16 a).
 rewrite clamp_sat, s16_pattern by lia. reflexivity.
Qed.

Definition rvv_fixed_lane (izp m ozp x : Z) : Z :=
 rv_clip16_8
  (u16 (clampZ (-32768) 32767
    (RvvModel.s16
      (rv_smul16
        (u16 (Z.shiftl (u16 (0-u16 (RvvModel.s8 (u8 x)-RvvModel.s8 izp))) (7 mod 16)))
        (-m) 0) + RvvModel.s16 ozp))) 0 2.

Lemma fixed_lane_matches : forall izp m ozp x,
 -128<=izp<=127 -> -128<=x<=127 ->
 rvv_fixed_lane izp m ozp x = cvt_bits izp m ozp x.
Proof.
 intros izp m ozp x Hizp Hx.
 assert (Hload : RvvModel.s8 (u8 x)=x).
 { rewrite s8_encoded. unfold u8, NeonLib.w8. rewrite Z.mod_mod by lia.
   apply s8_w8. lia. }
 unfold rvv_fixed_lane. rewrite Hload, signed8_identity by lia.
 rewrite neg_mod16. replace (- (x-izp)) with (izp-x) by ring.
 change (7 mod 16) with 7. rewrite Z.shiftl_mul_pow2 by lia.
 change (2^7) with 128.
 rewrite smul_encoded by apply w16_range.
 rewrite add_encoded by apply w16_range.
 rewrite clip_encoded.
 - reflexivity.
 - unfold NeonLib.nl_qadd_s16. apply w16_range.
Qed.

Lemma cvt_bits_range : forall izp m ozp x, 0<=cvt_bits izp m ozp x<256.
Proof. intros. unfold cvt_bits, NeonLib.nl_qmovn_s16. apply w8_range. Qed.

Lemma Znth_map_Z : forall (f:Z->Z) (A:list Z) j,
 0<=j<Zlength A -> Znth j (map f A) 0 = f (Znth j A 0).
Proof.
 intros f A j Hj. unfold Znth.
 assert (Hn : (Z.to_nat j < length (map f A))%nat).
 { rewrite length_map. rewrite Zlength_correct in Hj. lia. }
 rewrite (nth_indep _ 0 (f 0) Hn). rewrite map_nth. reflexivity.
Qed.
Lemma cvt_input_nth : forall A j, cvt_input A -> 0<=j<Zlength A ->
 -128<=Znth j A 0<=127.
Proof.
 intros A j HF Hj. unfold cvt_input in HF. rewrite Forall_forall in HF.
 apply HF. unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.

Definition rvv_out vl W izp m ozp T0 T1 T2 T3 T4 T5 T6 :=
 rv_vse_s8_list vl
 (rv_vnclip_16_8_general_list vl
  (rv_vsadd16_list vl
   (rv_vsmul16_vx_list vl
    (rv_vsll16_list vl
     (rv_vrsub16_list vl
      (rv_vwsub8_16_list vl (rv_vle_s8_list vl W ++ T0) izp ++ T1) 0 ++ T2) 7 ++ T3)
     (-m) 0 ++ T4) ozp ++ T5) 0 2 ++ T6).

Ltac rv_lengths := repeat first [rewrite Zlength_vgen by lia | rewrite Zlength_app | rewrite cvt_values_length | rewrite Zlength_sublist by lia].
Ltac rv_lane := repeat first [rewrite Znth_vgen by lia | rewrite app_Znth1 by (rv_lengths; lia) | progress cbn beta].

Lemma rvv_out_correct : forall vl W izp m ozp T0 T1 T2 T3 T4 T5 T6,
 0<=vl<=Zlength W -> cvt_input W -> -128<=izp<=127 ->
 rvv_out vl W izp m ozp T0 T1 T2 T3 T4 T5 T6 =
 cvt_values izp m ozp (sublist 0 vl W).
Proof.
 intros vl W izp m ozp T0 T1 T2 T3 T4 T5 T6 Hv HW Hz.
 apply (proj2 (list_eq_ext _ _ 0)). split.
 - unfold rvv_out, rv_vse_s8_list. rewrite Zlength_vgen by lia.
   rewrite cvt_values_length, Zlength_sublist by lia. lia.
 - intros j Hj. unfold rvv_out, rv_vse_s8_list in Hj.
   rewrite Zlength_vgen in Hj by lia.
   unfold rvv_out, rv_vse_s8_list, rv_vnclip_16_8_general_list, rv_vsadd16_list,
    rv_vsmul16_vx_list, rv_vsll16_list, rv_vrsub16_list, rv_vwsub8_16_list,
    rv_vle_s8_list, vmap1.
   rv_lane.
   unfold cvt_values. rewrite Znth_map_Z by (rewrite Zlength_sublist by lia; lia).
   rewrite Znth_sublist0 by lia.
   change (RvvModel.s8 (rvv_fixed_lane izp m ozp (Znth j W 0)) = cvt_byte izp m ozp (Znth j W 0)).
   rewrite fixed_lane_matches by (try assumption; eapply cvt_input_nth; eauto; lia).
   rewrite s8_pattern by apply cvt_bits_range. reflexivity.
Qed.

