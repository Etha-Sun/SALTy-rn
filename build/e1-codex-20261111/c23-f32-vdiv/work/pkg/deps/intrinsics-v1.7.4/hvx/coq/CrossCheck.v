(* Cross-check of the named Coq functions of the approved packages W06 (HvxL.HvxModel) and W15 (HvxX.HvxLists) against the
   unified HVX library (HvxLib).  Every lemma is a compiled proof; the package files are verbatim copies
   (lib/hvx/crosscheck/*, sha256 recorded by check_hvx.py).  Shapes: W06 uses byte lanes like the library; W15 uses 32 u32 lanes,
   related to the library through `hvx_words` (the 32-bit little-endian word view of a byte vector). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From HvxLib Require Import HvxModel HvxMem HvxViews HvxLemmas.
Require HvxL.HvxModel.
Require AvxX.LaneBase AvxX.AvxLists HvxX.HvxLists.
Import ListNotations.
Local Open Scope Z_scope.

Module W06 := HvxL.HvxModel.

(* ============================== W06 ============================== *)
Lemma w06_vgen_hgen : forall f, W06.vgen f = hgen 128 f.
Proof.
  intros f. apply list_ext_Znth.
  - rewrite W06.Zlength_vgen, Zlength_hgen by lia. reflexivity.
  - intros i Hi. rewrite W06.Zlength_vgen in Hi. unfold W06.vwidth in Hi.
    rewrite W06.Znth_vgen by (unfold W06.vwidth; lia). rewrite Znth_hgen by lia. reflexivity.
Qed.

Lemma w06_vror : forall v rt, W06.hvx_vror v rt = hvx_vror v rt.
Proof. intros. unfold W06.hvx_vror, hvx_vror. apply w06_vgen_hgen. Qed.

Lemma w06_lut32_lane : forall idx vv rt, W06.hvx_lut32_lane idx vv rt = hvx_lut32_lane idx vv rt.
Proof. intros. reflexivity. Qed.

Lemma w06_vlut32 : forall vu vv rt, Zlength vu = 128 -> W06.hvx_vlut32 vu vv rt = hvx_vlut32 vu vv rt.
Proof.
  intros vu vv rt H. unfold W06.hvx_vlut32, hvx_vlut32. apply list_ext_Znth.
  - rewrite Zlength_map_Z, Zlength_hgen by lia. exact H.
  - intros i Hi. rewrite Zlength_map_Z in Hi. rewrite Znth_hgen by lia.
    rewrite (Znth_map_in (fun x => W06.hvx_lut32_lane x vv rt) vu i 0 0) by lia. reflexivity.
Qed.

Lemma w06_vlut32or : forall vx vu vv rt, Zlength vx = 128 -> Zlength vu = 128 ->
  W06.hvx_vlut32or vx vu vv rt = hvx_vlut32or vx vu vv rt.
Proof.
  intros vx vu vv rt Hx Hu. unfold W06.hvx_vlut32or, hvx_vlut32or. apply list_ext_Znth.
  - rewrite Zlength_map_Z, Zlength_hgen by lia. rewrite !Zlength_correct in *.
    rewrite length_combine. lia.
  - intros i Hi. rewrite Zlength_map_Z in Hi. rewrite Zlength_correct, length_combine in Hi.
    rewrite !Zlength_correct in Hx, Hu.
    rewrite Znth_hgen by lia.
    rewrite (Znth_map_in (fun p => Z.lor (fst p) (W06.hvx_lut32_lane (snd p) vv rt)) (combine vx vu) i (0, 0)) by
      (rewrite Zlength_correct, length_combine; lia).
    assert (Hc : Znth i (combine vx vu) (0, 0) = (Znth i vx 0, Znth i vu 0)).
    { unfold Znth. apply combine_nth. lia. }
    rewrite Hc. simpl. reflexivity.
Qed.

Lemma fold_left_ext : forall {A B : Type} (f g : A -> B -> A), (forall a b, f a b = g a b) ->
  forall (l : list B) (a : A), fold_left f l a = fold_left g l a.
Proof. intros A B f g H l. induction l as [|b l IH]; intros a; simpl. reflexivity. rewrite H. apply IH. Qed.

Lemma w06_vshuff_stage : forall off p, W06.hvx_vshuff_stage off p = hvx_vshuff_stage off p.
Proof. intros. unfold W06.hvx_vshuff_stage, hvx_vshuff_stage. rewrite !w06_vgen_hgen. reflexivity. Qed.

Lemma w06_vshuff : forall vu vv rt, W06.hvx_vshuff vu vv rt = hvx_vshuff vu vv rt.
Proof.
  intros. unfold W06.hvx_vshuff, hvx_vshuff, W06.vshuff_offsets, hvx_vshuff_offsets.
  apply fold_left_ext. intros a b. rewrite w06_vshuff_stage. reflexivity.
Qed.

Lemma w06_vshuffW : forall vu vv rt, W06.hvx_vshuffW vu vv rt = hvx_vshuffW vu vv rt.
Proof.
  intros. unfold W06.hvx_vshuffW, hvx_vshuffW, W06.hvx_lo_W, W06.hvx_hi_W. rewrite w06_vshuff. reflexivity.
Qed.

Lemma w06_loW : forall w, W06.hvx_loW w = hvx_loW w.
Proof. intros. reflexivity. Qed.

(* W06's hvx_lo_W / hvx_hi_W act on the pair (fst, snd); the library's hvx_loW / hvx_hiW act on the 256-byte image *)
Lemma w06_lo_W : forall vu vv rt, Zlength vu = 128 -> Zlength vv = 128 ->
  W06.hvx_lo_W (W06.hvx_vshuff vu vv rt) = hvx_loW (hvx_vshuffW vu vv rt).
Proof.
  intros. rewrite w06_vshuff. unfold W06.hvx_lo_W, hvx_loW, hvx_vshuffW.
  destruct (Zlength_hvx_vshuff vu vv rt H H0) as [A B].
  pose proof (sublist_app_exact1 (fst (hvx_vshuff vu vv rt)) (snd (hvx_vshuff vu vv rt))) as E.
  rewrite A in E. rewrite E. reflexivity.
Qed.

Lemma w06_hi_W : forall vu vv rt, Zlength vu = 128 -> Zlength vv = 128 ->
  W06.hvx_hi_W (W06.hvx_vshuff vu vv rt) = hvx_hiW (hvx_vshuffW vu vv rt).
Proof.
  intros. rewrite w06_vshuff. unfold W06.hvx_hi_W, hvx_hiW, hvx_vshuffW.
  destruct (Zlength_hvx_vshuff vu vv rt H H0) as [A B].
  rewrite (sublist_split_app_r 128 256 128 (fst (hvx_vshuff vu vv rt)) (snd (hvx_vshuff vu vv rt))) by lia.
  replace (128 - 128) with 0 by lia. replace (256 - 128) with 128 by lia.
  pose proof (sublist_self (snd (hvx_vshuff vu vv rt)) 128 (eq_sym B)) as E.
  rewrite E. reflexivity.
Qed.

Lemma w06_vloadu : forall mem a, 0 <= a -> a + 128 <= Zlength mem ->
  W06.hvx_vloadu mem a = hvx_load_u8 mem a.
Proof.
  intros mem a H0 H1. unfold W06.hvx_vloadu, hvx_load_u8. rewrite w06_vgen_hgen. apply list_ext_Znth.
  - rewrite Zlength_hgen by lia. rewrite Zlength_sublist by lia. lia.
  - intros i Hi. rewrite Zlength_hgen in Hi by lia.
    rewrite Znth_hgen by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

(* ============================== W15 ============================== *)
(* AvxX.AvxLists.agen is hgen *)
Lemma agen_hgen : forall {A : Type} n (g : Z -> A), AvxX.AvxLists.agen n g = hgen n g.
Proof. intros. reflexivity. Qed.

Lemma M32_same : AvxX.LaneBase.M32 = M32.
Proof. reflexivity. Qed.
Lemma bits32_same : forall x, AvxX.LaneBase.bits32 x = bits32 x.
Proof. intros. reflexivity. Qed.
Lemma of32_same : forall z, AvxX.LaneBase.of32 z = of32 z.
Proof. intros. reflexivity. Qed.

Lemma splat_byte : forall x j k, 0 <= j < 32 -> 0 <= k < 4 -> Znth (4 * j + k) (hvx_vsplat x) 0 = u32_byte x k.
Proof.
  intros x j k Hj Hk. unfold hvx_vsplat. rewrite Znth_hgen by lia.
  destruct (div_mod_exact (4 * j + k) 4 j k) as [Q R]; try lia. rewrite R. reflexivity.
Qed.

Lemma w15_splat : forall x, hvx_words (hvx_vsplat x) = HvxX.HvxLists.hvx_splat_list x.
Proof.
  intros x. unfold HvxX.HvxLists.hvx_splat_list. rewrite agen_hgen. unfold hvx_words.
  apply hgen_ext. lia. intros j Hj. unfold hvx_word.
  rewrite <- (Z.add_0_r (4 * j)) at 1.
  rewrite (splat_byte x j 0), (splat_byte x j 1), (splat_byte x j 2), (splat_byte x j 3) by lia.
  rewrite <- (u32_byte_mod x 0), <- (u32_byte_mod x 1), <- (u32_byte_mod x 2), <- (u32_byte_mod x 3) by lia.
  apply word_of_u32_bytes. unfold M32. apply Z.mod_pos_bound. lia.
Qed.

Lemma words_range_vec : forall V, is_bvec 128 V -> words_in_range (hvx_words V).
Proof.
  intros V HV. split. apply Zlength_hvx_words.
  intros j Hj. rewrite Znth_hvx_words by lia. apply hvx_word_range; assumption.
Qed.

Lemma w15_and : forall V W, is_bvec 128 V -> is_bvec 128 W ->
  hvx_words (hvx_vand V W) = HvxX.HvxLists.hvx_and_list (hvx_words V) (hvx_words W).
Proof.
  intros V W HV HW. unfold HvxX.HvxLists.hvx_and_list, AvxX.AvxLists.amap2. rewrite agen_hgen.
  apply bytes_of_words_inj.
  - apply words_range_vec. apply is_bvec_vand; assumption.
  - apply words_in_range_hgen. intros j Hj. rewrite !Znth_hvx_words by lia.
    apply land_lt_M32; apply hvx_word_range; assumption.
  - rewrite bytes_words_bytes by (apply is_bvec_vand; assumption).
    rewrite bytes_of_words_land. rewrite !bytes_words_bytes by assumption. reflexivity.
Qed.

Lemma w15_or : forall V W, is_bvec 128 V -> is_bvec 128 W ->
  hvx_words (hvx_vor V W) = HvxX.HvxLists.hvx_or_list (hvx_words V) (hvx_words W).
Proof.
  intros V W HV HW. unfold HvxX.HvxLists.hvx_or_list, AvxX.AvxLists.amap2. rewrite agen_hgen.
  apply bytes_of_words_inj.
  - apply words_range_vec. apply is_bvec_vor; assumption.
  - apply words_in_range_hgen. intros j Hj. rewrite !Znth_hvx_words by lia.
    apply lor_lt_M32; apply hvx_word_range; assumption.
  - rewrite bytes_words_bytes by (apply is_bvec_vor; assumption).
    rewrite bytes_of_words_lor. rewrite !bytes_words_bytes by assumption. reflexivity.
Qed.

(* xnn_abs_f32 = vand(a, vsplat(0x7FFFFFFF)) *)
Lemma w15_abs : forall V, is_bvec 128 V ->
  HvxX.HvxLists.hvx_abs_list (hvx_words V) = hvx_words (hvx_vand V (hvx_vsplat 2147483647)).
Proof.
  intros V HV. rewrite w15_and by (try assumption; apply is_bvec_vsplat).
  rewrite w15_splat. reflexivity.
Qed.

(* xnn_loadu_f32 and xnn_load_tail_f32: both dereference an HVX_UVector pointer (the contract of W15: 32 floats, idx = 0) *)
Lemma w15_loadu : forall L idx, 0 <= idx ->
  HvxX.HvxLists.hvx_loadu_list (sublist idx (idx + 32) L) = hvx_words (hvx_load_f32 L idx).
Proof.
  intros L idx H0. rewrite hvx_words_load_f32. unfold HvxX.HvxLists.hvx_loadu_list. rewrite agen_hgen.
  apply hgen_ext. lia. intros j Hj. rewrite Znth_sublist by lia.
  replace (j + idx) with (idx + j) by lia. reflexivity.
Qed.

Lemma w15_storeu : forall V, is_bvec 128 V ->
  HvxX.HvxLists.hvx_storeu_list (hvx_words V) = hvx_store_f32 V.
Proof.
  intros V HV. unfold HvxX.HvxLists.hvx_storeu_list, hvx_store_f32. rewrite agen_hgen.
  apply hgen_ext_gen. intros j Hj. rewrite Znth_hvx_words by lia. reflexivity.
Qed.

(* xnn_store_tail_f32 = Q6_V_vstu_variable(out, 4n, v): the byte image of the n floats written is the first 4n bytes of v *)
Lemma w15_store_tail : forall n V, 0 <= n <= 32 -> is_bvec 128 V ->
  bytes_of_f32 (HvxX.HvxLists.hvx_store_tail_list n (hvx_words V)) = hvx_vstu_bytes (4 * n) V.
Proof.
  intros n V Hn HV. unfold HvxX.HvxLists.hvx_store_tail_list. rewrite agen_hgen.
  unfold bytes_of_f32. rewrite Zlength_hgen by lia. apply list_ext_Znth.
  - rewrite Zlength_bytes_of_words by lia. rewrite Zlength_hvx_vstu_bytes by (try lia; destruct HV; assumption). lia.
  - intros i Hi. rewrite Zlength_bytes_of_words in Hi by lia.
    rewrite Znth_bytes_of_words_i by lia.
    pose proof (div4_bounds i n Hi) as D. pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as M.
    rewrite (Znth_map_in bits32 (hgen n (fun j => AvxX.LaneBase.of32 (Znth j (hvx_words V) 0))) (i / 4) (of32 0) 0)
      by (rewrite Zlength_hgen by lia; lia).
    rewrite Znth_hgen by lia.
    rewrite Znth_hvx_words by lia. rewrite of32_same. rewrite bits32_of32 by (apply hvx_word_range; auto; lia).
    rewrite byte_of_word by (auto; lia).
    unfold hvx_vstu_bytes. rewrite Znth_sublist0 by lia.
    f_equal. pose proof (Z.div_mod i 4 ltac:(lia)). lia.
Qed.

Print Assumptions w06_vror.
