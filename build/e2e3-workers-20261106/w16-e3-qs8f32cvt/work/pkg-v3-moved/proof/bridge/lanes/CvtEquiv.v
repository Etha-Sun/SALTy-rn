(* Pure equivalence of the two per-element functions on the int8 domain, the char-array range fact, and the
   resulting outputs_related statement used by spec.c. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import SeparationLogic FloatLib.
From VcvtLanes Require Import LaneBase LaneLists FpCompute NeonLanes AvxLanes.
From VektoSpec Require Import Observation.
Import ListNotations.
Local Open Scope Z_scope.

Lemma modeq : forall a b q r, 0 < b -> 0 <= r < b -> a = b * q + r -> a mod b = r.
Proof.
  intros a b q r Hb Hr Ha. subst a. rewrite Z.add_comm, Z.mul_comm, Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma n_lane_x_lane : forall zp sc x,
  -128 <= zp <= 127 -> -128 <= x <= 127 -> n_lane zp sc x = x_lane zp sc x.
Proof.
  intros zp sc x Hzp Hx.
  assert (H1 : w16 (- zp + x) = x - zp).
  { unfold w16. destruct (Z_lt_dec (x - zp) 0) as [Hd|Hd].
    - assert (E : (- zp + x) mod 65536 = x - zp + 65536) by (apply (modeq _ _ (-1)); lia).
      rewrite E. assert (Hb : (x - zp + 65536) <? 32768 = false) by (apply Z.ltb_ge; lia). rewrite Hb. lia.
    - assert (E : (- zp + x) mod 65536 = x - zp) by (apply (modeq _ _ 0); lia).
      rewrite E. assert (Hb : (x - zp) <? 32768 = true) by (apply Z.ltb_lt; lia). rewrite Hb. lia. }
  assert (H2 : s32 ((x_cvt8_lane (x mod 256) - zp mod M32) mod M32) = x - zp).
  { unfold x_cvt8_lane, x_s8, s32, M32.
    destruct (Z_lt_dec x 0) as [Hneg|Hnn].
    - assert (Hm : x mod 256 = x + 256) by (apply (modeq _ _ (-1)); lia).
      rewrite Hm. assert (Hb : (x + 256) <? 128 = false) by (apply Z.ltb_ge; lia). rewrite Hb.
      assert (Hs : (x + 256 - 256) mod 4294967296 = x + 4294967296) by (replace (x + 256 - 256) with x by lia; apply (modeq _ _ (-1)); lia).
      rewrite Hs.
      destruct (Z_lt_dec zp 0) as [Hz|Hz].
      + assert (Hzm : zp mod 4294967296 = zp + 4294967296) by (apply (modeq _ _ (-1)); lia).
        rewrite Hzm. replace (x + 4294967296 - (zp + 4294967296)) with (x - zp) by lia.
        destruct (Z_lt_dec (x - zp) 0) as [Hd|Hd].
        * assert (Hdm : (x - zp) mod 4294967296 = x - zp + 4294967296) by (apply (modeq _ _ (-1)); lia).
          rewrite Hdm. assert (Hb2 : (x - zp + 4294967296) <? 2147483648 = false) by (apply Z.ltb_ge; lia). rewrite Hb2. lia.
        * rewrite (Z.mod_small (x - zp) 4294967296) by lia. assert (Hb2 : (x - zp) <? 2147483648 = true) by (apply Z.ltb_lt; lia). rewrite Hb2. lia.
      + rewrite (Z.mod_small zp 4294967296) by lia. replace (x + 4294967296 - zp) with ((x - zp) + 4294967296) by lia.
        assert (Hdm : (x - zp + 4294967296) mod 4294967296 = x - zp + 4294967296) by (apply Z.mod_small; lia).
        rewrite Hdm. assert (Hb2 : (x - zp + 4294967296) <? 2147483648 = false) by (apply Z.ltb_ge; lia). rewrite Hb2. lia.
    - rewrite (Z.mod_small x 256) by lia. assert (Hb : x <? 128 = true) by (apply Z.ltb_lt; lia). rewrite Hb.
      rewrite (Z.mod_small x 4294967296) by lia.
      destruct (Z_lt_dec zp 0) as [Hz|Hz].
      + assert (Hzm : zp mod 4294967296 = zp + 4294967296) by (apply (modeq _ _ (-1)); lia).
        rewrite Hzm. replace (x - (zp + 4294967296)) with ((x - zp) - 4294967296) by lia.
        assert (Hdm : (x - zp - 4294967296) mod 4294967296 = x - zp) by (apply (modeq _ _ (-1)); lia).
        rewrite Hdm. assert (Hb2 : (x - zp) <? 2147483648 = true) by (apply Z.ltb_lt; lia). rewrite Hb2. lia.
      + rewrite (Z.mod_small zp 4294967296) by lia.
        destruct (Z_lt_dec (x - zp) 0) as [Hd|Hd].
        * assert (Hdm : (x - zp) mod 4294967296 = x - zp + 4294967296) by (apply (modeq _ _ (-1)); lia).
          rewrite Hdm. assert (Hb2 : (x - zp + 4294967296) <? 2147483648 = false) by (apply Z.ltb_ge; lia). rewrite Hb2. lia.
        * rewrite (Z.mod_small (x - zp) 4294967296) by lia. assert (Hb2 : (x - zp) <? 2147483648 = true) by (apply Z.ltb_lt; lia). rewrite Hb2. lia. }
  unfold n_lane, n_mul_f32, n_cvt_s32_f32, n_addw16, x_lane, x_laneb, x_mul_lane, x_cvtps_lane, x_sub_lane.
  rewrite H1. rewrite H2.
  rewrite !of32_bits32. reflexivity.
Qed.

Lemma cvt_lists_eq : forall zp sc X,
  -128 <= zp <= 127 -> (forall i, 0 <= i < Zlength X -> -128 <= Znth i X 0 <= 127) ->
  cvt_neon_list zp sc X = cvt_avx_list zp sc X.
Proof.
  intros zp sc X Hzp HX. unfold cvt_neon_list, cvt_avx_list.
  apply map_ext_in. intros x Hin.
  destruct (In_nth X x 0 Hin) as [n [Hn Hnx]].
  assert (Hr : -128 <= x <= 127).
  { rewrite <- Hnx. replace (nth n X 0) with (Znth (Z.of_nat n) X 0) by (unfold Znth; rewrite Nat2Z.id; reflexivity).
    apply HX. rewrite Zlength_correct. lia. }
  apply n_lane_x_lane; [exact Hzp | exact Hr].
Qed.

Lemma same_value_refl : forall a, same_value a a.
Proof.
  intros a. unfold same_value, fp32_eq, fp32_isNaN, fp32_compare.
  destruct a as [s|s|s pl Hpl|s m e He]; simpl.
  - left. destruct s; reflexivity.
  - left. destruct s; reflexivity.
  - right. split; reflexivity.
  - left. rewrite (Binary.Bcompare_correct 24 128 (Binary.B754_finite 24 128 s m e He) (Binary.B754_finite 24 128 s m e He) eq_refl eq_refl).
    rewrite Raux.Rcompare_Eq; reflexivity.
Qed.

Lemma outputs_related_of_eq : forall l1 l2, l1 = l2 -> outputs_related l1 l2.
Proof.
  intros l1 l2 H. subst l2. unfold outputs_related. induction l1; constructor; [apply same_value_refl | assumption].
Qed.

Lemma outputs_related_cvt : forall zp sc X b,
  -128 <= zp <= 127 -> 0 <= b <= Zlength X ->
  (forall i, 0 <= i < Zlength X -> -128 <= Znth i X 0 <= 127) ->
  outputs_related (cvt_neon_list zp sc (sublist 0 b X)) (cvt_avx_list zp sc (sublist 0 b X)).
Proof.
  intros zp sc X b Hzp Hb HX.
  apply outputs_related_of_eq. apply cvt_lists_eq; [exact Hzp |].
  intros i Hi. rewrite Zlength_sublist0 in Hi by lia.
  rewrite Znth_sublist0 by lia. apply HX. lia.
Qed.

(* ---- relational contracts: both kernels' output lanes are related by the observation ---- *)
Lemma lane_ok_related : forall zp sc x l l',
  -128 <= zp <= 127 -> -128 <= x <= 127 ->
  n_lane_ok zp sc x l -> x_lane_ok zp sc x l' -> same_value l l'.
Proof.
  intros zp sc x l l' Hzp Hx Hn Ha.
  pose proof (n_lane_x_lane zp sc x Hzp Hx) as E.
  unfold n_lane, n_mul_f32, x_lane, x_laneb, x_mul_lane in E.
  rewrite !of32_bits32 in E.
  unfold n_lane_ok, n_mul_ok, fp32_mul_ok in Hn.
  unfold x_lane_ok, fp32_mul_ok in Ha.
  rewrite <- E in Ha.
  unfold same_value.
  destruct Hn as [Hn | [Hn1 Hn2]]; destruct Ha as [Ha | [Ha1 Ha2]].
  - subst l l'. apply same_value_refl.
  - right. split; [subst l; exact Ha1 | exact Ha2].
  - right. split; [exact Hn2 | subst l'; exact Hn1].
  - right. split; assumption.
Qed.

Lemma Forall2_of_nth : forall {A B : Type} (R : A -> B -> Prop) (da : A) (db : B) l1 l2,
  length l1 = length l2 -> (forall i, (i < length l1)%nat -> R (nth i l1 da) (nth i l2 db)) -> Forall2 R l1 l2.
Proof.
  intros A B R da db l1. induction l1 as [|a l1 IH]; intros [|b l2] Hl H; simpl in Hl; try discriminate.
  - constructor.
  - constructor.
    + exact (H 0%nat ltac:(simpl; lia)).
    + apply IH; [lia|]. intros i Hi. exact (H (S i) ltac:(simpl; lia)).
Qed.

Lemma outputs_related_rel : forall zp sc X L R,
  -128 <= zp <= 127 ->
  (forall i, 0 <= i < Zlength X -> -128 <= Znth i X 0 <= 127) ->
  cvt_neon_rel zp sc X L -> cvt_avx_rel zp sc X R -> outputs_related L R.
Proof.
  intros zp sc X L R Hzp HX [HLl HL] [HRl HR].
  unfold outputs_related.
  apply (Forall2_of_nth same_value (of32 0) (of32 0)).
  - rewrite Zlength_correct in HLl, HRl. lia.
  - intros i Hi.
    assert (Hi' : 0 <= Z.of_nat i < Zlength X) by (rewrite Zlength_correct in HLl; lia).
    pose proof (HL _ Hi') as H1. pose proof (HR _ Hi') as H2.
    pose proof (HX _ Hi') as H3.
    assert (Hn : forall (l : list fp32), nth i l (of32 0) = Znth (Z.of_nat i) l (of32 0))
      by (intros; unfold Znth; rewrite Nat2Z.id; reflexivity).
    rewrite !Hn. exact (lane_ok_related zp sc _ _ _ Hzp H3 H1 H2).
Qed.
