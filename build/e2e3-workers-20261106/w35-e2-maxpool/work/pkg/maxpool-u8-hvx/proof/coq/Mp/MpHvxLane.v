(* MpHvxLane: lane lemmas of the HVX byte registers (lists of 128 bytes) used by the maxpool HVX units.
   s8: the lane's signed view hvx_s8 is the model value (VektoRvv s8); u8: the lane is the model value. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From HvxLib Require Import HvxModel HvxViews HvxExt HvxWrap.
From VektoRvv Require Import RvvModel.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2 MpChunk MpChunk2 MpChunk4.
Import ListNotations.
Local Open Scope Z_scope.

(* a register whose lanes are bytes *)
Definition hb (l : list Z) : Prop := forall j, 0 <= j < 128 -> 0 <= Znth j l 0 < 256.

Lemma hvx_s8_is_s8 : forall z, hvx_s8 (z mod 256) = s8 z.
Proof.
  intros z. unfold hvx_s8, s8. reflexivity.
Qed.

Lemma hvx_s8_byte : forall b, 0 <= b < 256 -> hvx_s8 b = s8 b.
Proof. intros b H. rewrite <- (Z.mod_small b 256) at 1 by lia. apply hvx_s8_is_s8. Qed.

Lemma hvx_s8_range : forall b, 0 <= b < 256 -> -128 <= hvx_s8 b <= 127.
Proof. intros b H. unfold hvx_s8. destruct (Z.ltb_spec b 128); lia. Qed.

(* ---- s8 ops ---- *)
Lemma hb_vmaxb : forall U V, hb (hvx_vmaxb U V).
Proof.
  intros U V j Hj. unfold hvx_vmaxb. rewrite Znth_hgen by lia. apply Z.mod_pos_bound. lia.
Qed.
Lemma hb_vminb : forall U V, hb (hvx_vminb U V).
Proof.
  intros U V j Hj. unfold hvx_vminb. rewrite Znth_hgen by lia. apply Z.mod_pos_bound. lia.
Qed.
Lemma hb_vsplatb : forall x, hb (hvx_vsplatb x).
Proof.
  intros x j Hj. unfold hvx_vsplatb. rewrite Znth_hgen by lia. apply Z.mod_pos_bound. lia.
Qed.
Lemma hb_copy : forall V, hb V -> hb (hvx_copy V).
Proof. intros V H. exact H. Qed.

Lemma Znth_load_s8 : forall L idx j, 0 <= idx -> idx + 128 <= Zlength L -> 0 <= j < 128 ->
  Znth j (hvx_load_s8 L idx) 0 = (Znth (idx + j) L 0) mod 256.
Proof.
  intros L idx j H0 H1 Hj. unfold hvx_load_s8.
  rewrite (Znth_map_in (fun z => z mod 256) (sublist idx (idx + 128) L) j 0) by (rewrite Zlength_sublist by lia; lia).
  rewrite Znth_sublist by lia. f_equal. f_equal. lia.
Qed.

Lemma hb_load_s8 : forall L idx, 0 <= idx -> idx + 128 <= Zlength L -> hb (hvx_load_s8 L idx).
Proof.
  intros L idx H0 H1 j Hj. rewrite Znth_load_s8 by lia. apply Z.mod_pos_bound. lia.
Qed.

Lemma sl_vmaxb : forall U V j, hb U -> hb V -> 0 <= j < 128 ->
  hvx_s8 (Znth j (hvx_vmaxb U V) 0) = Z.max (hvx_s8 (Znth j U 0)) (hvx_s8 (Znth j V 0)).
Proof.
  intros U V j HU HV Hj. unfold hvx_vmaxb. rewrite Znth_hgen by lia.
  rewrite hvx_s8_is_s8.
  pose proof (hvx_s8_range _ (HU j Hj)). pose proof (hvx_s8_range _ (HV j Hj)).
  apply s8_in. lia.
Qed.

Lemma sl_vminb : forall U V j, hb U -> hb V -> 0 <= j < 128 ->
  hvx_s8 (Znth j (hvx_vminb U V) 0) = Z.min (hvx_s8 (Znth j U 0)) (hvx_s8 (Znth j V 0)).
Proof.
  intros U V j HU HV Hj. unfold hvx_vminb. rewrite Znth_hgen by lia.
  rewrite hvx_s8_is_s8.
  pose proof (hvx_s8_range _ (HU j Hj)). pose proof (hvx_s8_range _ (HV j Hj)).
  apply s8_in. lia.
Qed.

Lemma sl_vsplatb : forall x j, 0 <= j < 128 -> hvx_s8 (Znth j (hvx_vsplatb x) 0) = s8 x.
Proof.
  intros x j Hj. unfold hvx_vsplatb. rewrite Znth_hgen by lia. apply hvx_s8_is_s8.
Qed.

Lemma sl_load_s8 : forall L idx j, 0 <= idx -> idx + 128 <= Zlength L -> 0 <= j < 128 ->
  hvx_s8 (Znth j (hvx_load_s8 L idx) 0) = s8 (Znth (idx + j) L 0).
Proof.
  intros L idx j H0 H1 Hj. rewrite Znth_load_s8 by lia. apply hvx_s8_is_s8.
Qed.

Lemma Zlength_store_s8 : forall V, Zlength V = 128 -> Zlength (hvx_store_s8 V) = 128.
Proof. intros. apply Zlength_hvx_store_s8. exact H. Qed.

Lemma Znth_store_s8 : forall V j, 0 <= j < Zlength V -> Znth j (hvx_store_s8 V) 0 = hvx_s8 (Znth j V 0).
Proof.
  intros V j Hj. unfold hvx_store_s8.
  rewrite (Znth_map_in hvx_s8 V j 0) by lia. reflexivity.
Qed.

Lemma Znth_vstu_s : forall n V j, 0 <= j < n -> n <= Zlength V -> 0 <= n ->
  Znth j (hvx_vstu_bytes_s n V) 0 = hvx_s8 (Znth j V 0).
Proof.
  intros n V j Hj Hn H0. unfold hvx_vstu_bytes_s, hvx_vstu_bytes.
  assert (Hl : Zlength (sublist 0 n V) = n) by (rewrite Zlength_sublist by lia; lia).
  rewrite (Znth_map_in hvx_s8 (sublist 0 n V) j 0) by lia.
  rewrite Znth_sublist by lia. f_equal. f_equal. lia.
Qed.

Lemma Zlength_vstu_s : forall n V, 0 <= n -> n <= Zlength V -> Zlength (hvx_vstu_bytes_s n V) = n.
Proof. intros. apply Zlength_hvx_vstu_bytes_s; lia. Qed.

(* ---- u8 ops ---- *)
Lemma Znth_vmaxub : forall U V j, 0 <= j < 128 -> Znth j (hvx_vmaxub U V) 0 = Z.max (Znth j U 0) (Znth j V 0).
Proof. intros. unfold hvx_vmaxub. rewrite Znth_hgen by lia. reflexivity. Qed.
Lemma Znth_vminub : forall U V j, 0 <= j < 128 -> Znth j (hvx_vminub U V) 0 = Z.min (Znth j U 0) (Znth j V 0).
Proof. intros. unfold hvx_vminub. rewrite Znth_hgen by lia. reflexivity. Qed.
Lemma hb_vmaxub : forall U V, hb U -> hb V -> hb (hvx_vmaxub U V).
Proof. intros U V HU HV j Hj. rewrite Znth_vmaxub by lia. pose proof (HU j Hj). pose proof (HV j Hj). lia. Qed.
Lemma hb_vminub : forall U V, hb U -> hb V -> hb (hvx_vminub U V).
Proof. intros U V HU HV j Hj. rewrite Znth_vminub by lia. pose proof (HU j Hj). pose proof (HV j Hj). lia. Qed.
Lemma Znth_vsplatb : forall x j, 0 <= j < 128 -> Znth j (hvx_vsplatb x) 0 = x mod 256.
Proof. intros. unfold hvx_vsplatb. rewrite Znth_hgen by lia. reflexivity. Qed.
Lemma Znth_load_u8 : forall L idx j, 0 <= idx -> idx + 128 <= Zlength L -> 0 <= j < 128 ->
  Znth j (hvx_load_u8 L idx) 0 = Znth (idx + j) L 0.
Proof.
  intros L idx j H0 H1 Hj. unfold hvx_load_u8. rewrite Znth_sublist by lia. f_equal. lia.
Qed.
Lemma hb_load_u8 : forall L idx, 0 <= idx -> idx + 128 <= Zlength L -> Forall (fun x => 0 <= x < 256) L -> hb (hvx_load_u8 L idx).
Proof.
  intros L idx H0 H1 HF j Hj. rewrite Znth_load_u8 by lia.
  exact (Forall_Znth_L (fun x => 0 <= x < 256) L (idx + j) HF ltac:(lia)).
Qed.
Lemma Znth_vstu_u : forall n V j, 0 <= j < n -> n <= Zlength V -> Znth j (hvx_vstu_bytes n V) 0 = Znth j V 0.
Proof. intros. unfold hvx_vstu_bytes. rewrite Znth_sublist by lia. f_equal. lia. Qed.

(* ---- partially initialised loads ---- *)
Lemma ld_mix_lane : forall idx S R, hvx_ld_mix_rel idx S R ->
  Zlength R = 128 /\ hb R /\ forall j v, 0 <= j < 128 -> Znth (idx + j) S None = Some v -> Znth j R 0 = v mod 256.
Proof.
  intros idx S R H. unfold hvx_ld_mix_rel, hvx_ld_mix_relb in H.
  apply andb_prop in H as [H1 H2].
  apply Z.eqb_eq in H1.
  rewrite forallb_forall in H2.
  split; [exact H1|]. split.
  - intros j Hj. specialize (H2 j ltac:(apply in_map_iff; exists (Z.to_nat j); split; [lia | apply in_seq; lia])).
    apply andb_prop in H2 as [H2 _]. apply andb_prop in H2 as [Ha Hb].
    apply Z.leb_le in Ha. apply Z.ltb_lt in Hb. lia.
  - intros j v Hj Hv. specialize (H2 j ltac:(apply in_map_iff; exists (Z.to_nat j); split; [lia | apply in_seq; lia])).
    apply andb_prop in H2 as [_ H2]. rewrite Hv in H2. apply Z.eqb_eq in H2. exact H2.
Qed.

(* a load of a fully defined window is the plain load *)
Lemma ld_mix_all_s : forall F idx R, 0 <= idx -> idx + 128 <= Zlength F -> hvx_ld_mix_rel idx (hvx_some_all F) R -> R = hvx_load_s8 F idx.
Proof.
  intros F idx R H0 H1 H. destruct (ld_mix_lane _ _ _ H) as (HL & HB & HV).
  apply list_ext_Znth.
  - rewrite HL. symmetry. apply Zlength_hvx_load_s8; lia.
  - intros j Hj. rewrite HL in Hj.
    rewrite Znth_load_s8 by lia.
    apply (HV j (Znth (idx + j) F 0) ltac:(lia)).
    apply hvx_some_all_Znth. lia.
Qed.

Lemma ld_mix_all_u : forall F idx R, 0 <= idx -> idx + 128 <= Zlength F -> Forall (fun x => 0 <= x < 256) F -> hvx_ld_mix_rel idx (hvx_some_all F) R -> R = hvx_load_u8 F idx.
Proof.
  intros F idx R H0 H1 HF H. destruct (ld_mix_lane _ _ _ H) as (HL & HB & HV).
  apply list_ext_Znth.
  - rewrite HL. unfold hvx_load_u8. rewrite Zlength_sublist by lia. lia.
  - intros j Hj. rewrite HL in Hj.
    rewrite Znth_load_u8 by lia.
    rewrite (HV j (Znth (idx + j) F 0) ltac:(lia)).
    + apply Z.mod_small. exact (Forall_Znth_L (fun x => 0 <= x < 256) F (idx + j) HF ltac:(lia)).
    + apply hvx_some_all_Znth. lia.
Qed.

(* the tail-safe load: lanes below n are the window's cells *)
Lemma ld_mix_pre_lane : forall W n R, Zlength W = n -> 0 <= n -> n <= 128 ->
  hvx_ld_mix_rel 0 (hvx_some_pre (hvx_win W 0 n) (128 - n)) R ->
  Zlength R = 128 /\ hb R /\ forall j, 0 <= j < n -> Znth j R 0 = (Znth j W 0) mod 256.
Proof.
  intros W n R HW Hn0 Hn1 H. destruct (ld_mix_lane _ _ _ H) as (HL & HB & HV).
  split; [exact HL|]. split; [exact HB|].
  intros j Hj.
  assert (Hw : hvx_win W 0 n = W) by (unfold hvx_win; replace (0 + n) with n by lia; rewrite <- HW; apply sublist_self; lia).
  assert (HS : Znth (0 + j) (hvx_some_pre (hvx_win W 0 n) (128 - n)) None = Some (Znth j W 0)).
  { rewrite hvx_some_pre_Znth by (rewrite ?Zlength_hvx_win; try rewrite Hw; lia).
    rewrite Hw. destruct (Z.ltb_spec (0 + j) (Zlength W)); [|lia]. replace (0 + j) with j by lia. reflexivity. }
  apply (HV j (Znth j W 0) ltac:(lia) HS).
Qed.

(* QCP's casts of the int / unsigned int parameters of params to the 8-bit argument of xnn_set1_*: the splat only sees the low 8 bits *)
From compcert.lib Require Import Coqlib.
From SimpleC.SL Require Import IntLib.

Lemma hv_splat_sl8 : forall v, hvx_vsplatb (signed_last_nbits v 8) = hvx_vsplatb v.
Proof.
  intros v. unfold hvx_vsplatb.
  assert (E : signed_last_nbits v 8 mod 256 = v mod 256).
  { unfold signed_last_nbits. change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
    destruct (Coqlib.zlt (v mod 256) 128).
    - apply Z.mod_mod; lia.
    - replace (v mod 256 - 256) with (v mod 256 + (-1) * 256) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod; lia. }
  rewrite E. reflexivity.
Qed.

Lemma hv_splat_ul8 : forall v, hvx_vsplatb (unsigned_last_nbits v 8) = hvx_vsplatb v.
Proof.
  intros v. unfold hvx_vsplatb.
  assert (E : unsigned_last_nbits v 8 mod 256 = v mod 256).
  { unfold unsigned_last_nbits. change (2 ^ 8) with 256. apply Z.mod_mod; lia. }
  rewrite E. reflexivity.
Qed.
