(* MpX86St: byte-level facts of xnn_store_tail: the register invariant mp_tinv under the three shifts and the stored bytes. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
Import Snaive_C_Rules64.
From Mp Require Import MpModel MpModel2 MpX86 MpX86Cell.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma s8c_s8 : forall x, s8c x = s8 (x mod 256).
Proof.
  intros x. unfold s8c, s8.
  pose proof (Z.mod_pos_bound x 256 ltac:(lia)) as H.
  rewrite <- (Z.add_mod_idemp_l x 128 256) by lia.
  destruct (Z.ltb_spec (x mod 256) 128).
  - rewrite (Z.mod_small (x mod 256 + 128) 256) by lia. lia.
  - assert (E : x mod 256 + 128 = (x mod 256 - 128) + 1 * 256) by lia.
    rewrite E. rewrite Z.mod_add by lia. rewrite (Z.mod_small (x mod 256 - 128) 256) by lia. lia.
Qed.

Lemma reg_len : forall V, mp_reg_ok V -> Zlength V = 4.
Proof. intros V [H _]. exact H. Qed.

Lemma reg_lane : forall V j, mp_reg_ok V -> 0 <= j < 4 -> 0 <= Znth j V 0 < M32.
Proof. intros V j [_ H] Hj. apply H. exact Hj. Qed.

Lemma tail_bytes_s : forall V c, mp_tail_bytes 1 V c = x86_store_bytes_s V c.
Proof. intros. unfold mp_tail_bytes. simpl. reflexivity. Qed.

Lemma tail_bytes_u : forall V c, mp_tail_bytes 0 V c = x86_store_bytes_u V c.
Proof. intros. unfold mp_tail_bytes. simpl. reflexivity. Qed.

Lemma tail_bytes_zero_s : forall V, mp_tail_bytes 1 V 0 = nil.
Proof. intros. rewrite tail_bytes_s. reflexivity. Qed.

Lemma tail_bytes_zero_u : forall V, mp_tail_bytes 0 V 0 = nil.
Proof. intros. rewrite tail_bytes_u. reflexivity. Qed.

(* the stored bytes after s + j bytes = the first s bytes followed by j more *)
Lemma tail_bytes_app_s : forall V s j, 0 <= s -> 0 <= j ->
  mp_tail_bytes 1 V (s + j) = mp_tail_bytes 1 V s ++ agen j (fun k => s8 (bsel V (s + k))).
Proof.
  intros V s j Hs Hj. rewrite (tail_bytes_s V (s + j)), (tail_bytes_s V s). unfold x86_store_bytes_s.
  apply (list_ext_Z _ _ (s + j)).
  - apply Zlength_agen. lia.
  - rewrite Zlength_app. rewrite !Zlength_agen by lia. lia.
  - intros k Hk. rewrite Znth_agen by lia.
    destruct (Z.ltb_spec k s).
    + rewrite app_Znth1 by (rewrite Zlength_agen; lia). rewrite Znth_agen by lia. reflexivity.
    + rewrite app_Znth2 by (rewrite Zlength_agen; lia). rewrite Zlength_agen by lia.
      rewrite Znth_agen by lia. unfold bsel. replace (s + (k - s)) with k by lia. reflexivity.
Qed.

Lemma tail_bytes_app_u : forall V s j, 0 <= s -> 0 <= j ->
  mp_tail_bytes 0 V (s + j) = mp_tail_bytes 0 V s ++ agen j (fun k => bsel V (s + k)).
Proof.
  intros V s j Hs Hj. rewrite (tail_bytes_u V (s + j)), (tail_bytes_u V s). unfold x86_store_bytes_u.
  apply (list_ext_Z _ _ (s + j)).
  - apply Zlength_agen. lia.
  - rewrite Zlength_app. rewrite !Zlength_agen by lia. lia.
  - intros k Hk. rewrite Znth_agen by lia.
    destruct (Z.ltb_spec k s).
    + rewrite app_Znth1 by (rewrite Zlength_agen; lia). rewrite Znth_agen by lia. reflexivity.
    + rewrite app_Znth2 by (rewrite Zlength_agen; lia). rewrite Zlength_agen by lia.
      rewrite Znth_agen by lia. unfold bsel. replace (s + (k - s)) with k by lia. reflexivity.
Qed.

Lemma tinv_id : forall V c, mp_reg_ok V -> mp_tinv V V c 0.
Proof. intros. split; [assumption|]. intros k Hk. replace (0 + k) with k by lia. reflexivity. Qed.

Lemma tinv_unpackhi : forall V c, mp_reg_ok V -> c <= 16 -> mp_tinv (x86_mm_unpackhi_epi64 V V) V c 8.
Proof.
  intros V c HV Hc. split.
  - split.
    + unfold x86_mm_unpackhi_epi64. apply Zlength_agen. lia.
    + intros j Hj. unfold x86_mm_unpackhi_epi64. rewrite Znth_agen by lia.
      destruct (Z.ltb_spec j 2); apply reg_lane; try assumption; lia.
  - intros k Hk. unfold bsel, x86_mm_unpackhi_epi64.
    assert (Hk4 : 0 <= k / 4 < 2) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    rewrite Znth_agen by lia.
    destruct (Z.ltb_spec (k / 4) 2); [|lia].
    replace ((8 + k) / 4) with (2 + k / 4) by (replace (8 + k) with (k + 2 * 4) by lia; rewrite Z.div_add by lia; lia).
    replace ((8 + k) mod 4) with (k mod 4) by (replace (8 + k) with (k + 2 * 4) by lia; rewrite Z.mod_add by lia; reflexivity).
    reflexivity.
Qed.

Lemma srli64_lane : forall W j, mp_reg_ok W -> 0 <= j < 4 ->
  Znth j (x86_mm_srli_epi64 W 32) 0 = if j mod 2 =? 0 then Znth (j + 1) W 0 else 0.
Proof.
  intros W j HW Hj. unfold x86_mm_srli_epi64. rewrite Znth_agen by lia.
  cbv zeta. replace (32 <? 64) with true by reflexivity.
  assert (Hq : 0 <= j / 2 < 2) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  pose proof (reg_lane W (2 * (j / 2)) HW ltac:(lia)) as L0.
  pose proof (reg_lane W (2 * (j / 2) + 1) HW ltac:(lia)) as L1.
  set (a := Znth (2 * (j / 2)) W 0) in *. set (b := Znth (2 * (j / 2) + 1) W 0) in *.
  assert (Hr : (a + M32 * b) / 2 ^ 32 = b).
  { replace (2 ^ 32) with M32 by reflexivity. rewrite (Z.mul_comm M32 b), Z.add_comm. rewrite Z.div_add_l by (unfold M32 in *; lia).
    rewrite (Z.div_small a M32) by lia. lia. }
  rewrite Hr.
  assert (Hjm : j mod 2 = 0 \/ j mod 2 = 1) by (pose proof (Z.mod_pos_bound j 2 ltac:(lia)); lia).
  destruct Hjm as [E | E].
  - rewrite E. simpl. rewrite Z.mod_small by (unfold M32 in *; lia).
    assert (j = 2 * (j / 2)) by (pose proof (Z.div_mod j 2 ltac:(lia)); lia).
    replace (j + 1) with (2 * (j / 2) + 1) by lia. reflexivity.
  - rewrite E. simpl. unfold M32 in *. apply Z.div_small. lia.
Qed.

Lemma tinv_srli64 : forall W V c s, mp_tinv W V c s -> c <= s + 8 -> mp_tinv (x86_mm_srli_epi64 W 32) V c (s + 4).
Proof.
  intros W V c s [HW HB] Hc. split.
  - split.
    + unfold x86_mm_srli_epi64. apply Zlength_agen. lia.
    + intros j Hj. rewrite srli64_lane by assumption.
      destruct (j mod 2 =? 0) eqn:E.
      * apply Z.eqb_eq in E. pose proof (Z.div_mod j 2 ltac:(lia)). apply reg_lane; [assumption | lia].
      * unfold M32. lia.
  - intros k Hk. unfold bsel.
    assert (Hk4 : k / 4 = 0) by (apply Z.div_small; lia).
    rewrite Hk4. rewrite srli64_lane by (try assumption; lia). simpl.
    replace (0 mod 2 =? 0) with true by reflexivity. simpl.
    pose proof (HB (4 + k) ltac:(lia)) as H. unfold bsel in H.
    replace ((4 + k) / 4) with 1 in H by (replace (4 + k) with (k + 1 * 4) by lia; rewrite Z.div_add by lia; rewrite Hk4; lia).
    replace ((4 + k) mod 4) with (k mod 4) in H by (replace (4 + k) with (k + 1 * 4) by lia; rewrite Z.mod_add by lia; reflexivity).
    replace (s + 4 + k) with (s + (4 + k)) by lia. exact H.
Qed.

Lemma srli32_lane : forall W j, mp_reg_ok W -> 0 <= j < 4 ->
  Znth j (x86_mm_srli_epi32 W 16) 0 = Znth j W 0 / 65536.
Proof.
  intros W j HW Hj. unfold x86_mm_srli_epi32, lw1. rewrite Znth_agen by lia.
  unfold l_srli_epi32. replace (16 <? 32) with true by reflexivity. reflexivity.
Qed.

Lemma tinv_srli32 : forall W V c s, mp_tinv W V c s -> c <= s + 4 -> mp_tinv (x86_mm_srli_epi32 W 16) V c (s + 2).
Proof.
  intros W V c s [HW HB] Hc. split.
  - split.
    + unfold x86_mm_srli_epi32, lw1. apply Zlength_agen. lia.
    + intros j Hj. rewrite srli32_lane by assumption.
      pose proof (reg_lane W j HW Hj) as L. unfold M32 in *.
      split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia].
  - intros k Hk. unfold bsel.
    assert (Hk4 : k / 4 = 0) by (apply Z.div_small; lia).
    rewrite Hk4. rewrite srli32_lane by (try assumption; lia).
    pose proof (HB (2 + k) ltac:(lia)) as H. unfold bsel in H.
    replace ((2 + k) / 4) with 0 in H by (symmetry; apply Z.div_small; lia).
    replace ((2 + k) mod 4) with (2 + k) in H by (symmetry; apply Z.mod_small; lia).
    replace (s + 2 + k) with (s + (2 + k)) by lia. rewrite <- H.
    unfold X86Base.byte.
    assert (Hk2 : k mod 4 = k) by (apply Z.mod_small; lia).
    rewrite Hk2.
    assert (E : 256 ^ (2 + k) = 65536 * 256 ^ k).
    { rewrite Z.pow_add_r by lia. change (256 ^ 2) with 65536. reflexivity. }
    rewrite E. rewrite Z.div_div by (try lia; apply Z.pow_pos_nonneg; lia). reflexivity.
Qed.

Lemma cvt_word : forall W, mp_reg_ok W -> unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 32 = Znth 0 W 0.
Proof.
  intros W HW. unfold unsigned_last_nbits, x86_mm_cvtsi128_si32, s32.
  pose proof (reg_lane W 0 HW ltac:(lia)) as L. unfold M32 in *.
  replace (2 ^ 32) with 4294967296 by reflexivity.
  destruct (Z.ltb_spec (Znth 0 W 0) 2147483648).
  - apply Z.mod_small. lia.
  - replace (Znth 0 W 0 - 4294967296) with (Znth 0 W 0 + (-1) * 4294967296) by lia.
    rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma cvt_word16 : forall W, mp_reg_ok W -> unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 16 = Znth 0 W 0 mod 65536.
Proof.
  intros W HW. unfold unsigned_last_nbits, x86_mm_cvtsi128_si32, s32.
  pose proof (reg_lane W 0 HW ltac:(lia)) as L. unfold M32 in *.
  replace (2 ^ 16) with 65536 by reflexivity.
  destruct (Z.ltb_spec (Znth 0 W 0) 2147483648).
  - reflexivity.
  - replace (Znth 0 W 0 - 4294967296) with (Znth 0 W 0 + (-65536) * 65536) by lia.
    rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma cvt_word8 : forall W, mp_reg_ok W -> unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 8 = Znth 0 W 0 mod 256.
Proof.
  intros W HW. unfold unsigned_last_nbits, x86_mm_cvtsi128_si32, s32.
  pose proof (reg_lane W 0 HW ltac:(lia)) as L. unfold M32 in *.
  replace (2 ^ 8) with 256 by reflexivity.
  destruct (Z.ltb_spec (Znth 0 W 0) 2147483648).
  - reflexivity.
  - replace (Znth 0 W 0 - 4294967296) with (Znth 0 W 0 + (-16777216) * 256) by lia.
    rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma cagen_agen : forall (n : Z) (g : Z -> Z), cagen n g = agen n g.
Proof. intros. reflexivity. Qed.

Lemma store4_s : forall W V c s, mp_tinv W V c s -> s + 4 <= c ->
  le_bytes_s (unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 32) 4 = agen 4 (fun k => s8 (bsel V (s + k))).
Proof.
  intros W V c s HT Hc. destruct HT as [HW HB] eqn:EH.
  rewrite cvt_word by assumption.
  unfold le_bytes_s. rewrite cagen_agen.
  apply (list_ext_Z _ _ 4).
  - apply Zlength_agen. lia.
  - apply Zlength_agen. lia.
  - intros k Hk. rewrite !Znth_agen by lia.
    rewrite s8c_s8. rewrite <- (HB k ltac:(lia)). unfold bsel, X86Base.byte.
    replace (k / 4) with 0 by (symmetry; apply Z.div_small; lia).
    replace (k mod 4) with k by (symmetry; apply Z.mod_small; lia). reflexivity.
Qed.

Lemma mod16_byte : forall w k, 0 <= k < 2 -> ((w mod 65536) / 256 ^ k) mod 256 = (w / 256 ^ k) mod 256.
Proof.
  intros w k Hk.
  assert (Hk' : k = 0 \/ k = 1) by lia.
  pose proof (Z.div_mod w 65536 ltac:(lia)) as D1.
  pose proof (Z.mod_pos_bound w 65536 ltac:(lia)) as B1.
  pose proof (Z.div_mod (w mod 65536) 256 ltac:(lia)) as D2.
  pose proof (Z.mod_pos_bound (w mod 65536) 256 ltac:(lia)) as B2.
  pose proof (Z.div_mod w 256 ltac:(lia)) as D3.
  pose proof (Z.mod_pos_bound w 256 ltac:(lia)) as B3.
  pose proof (Z.div_mod (w / 256) 256 ltac:(lia)) as D4.
  pose proof (Z.mod_pos_bound (w / 256) 256 ltac:(lia)) as B4.
  pose proof (Z.div_mod ((w mod 65536) / 256) 256 ltac:(lia)) as D5.
  pose proof (Z.mod_pos_bound ((w mod 65536) / 256) 256 ltac:(lia)) as B5.
  destruct Hk' as [E | E]; subst k.
  - change (256 ^ 0) with 1. rewrite !Z.div_1_r. nia.
  - change (256 ^ 1) with 256. nia.
Qed.

Lemma store2_s : forall W V c s, mp_tinv W V c s -> s + 2 <= c ->
  le_bytes_s (unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 16) 2 = agen 2 (fun k => s8 (bsel V (s + k))).
Proof.
  intros W V c s HT Hc. destruct HT as [HW HB] eqn:EH.
  rewrite cvt_word16 by assumption.
  unfold le_bytes_s. rewrite cagen_agen.
  apply (list_ext_Z _ _ 2).
  - apply Zlength_agen. lia.
  - apply Zlength_agen. lia.
  - intros k Hk. rewrite !Znth_agen by lia.
    rewrite s8c_s8. rewrite mod16_byte by lia. rewrite <- (HB k ltac:(lia)). unfold bsel, X86Base.byte.
    replace (k / 4) with 0 by (symmetry; apply Z.div_small; lia).
    replace (k mod 4) with k by (symmetry; apply Z.mod_small; lia). reflexivity.
Qed.

Lemma store1_s : forall W V c s, mp_tinv W V c s -> s + 1 <= c ->
  signed_last_nbits (unsigned_last_nbits (x86_mm_cvtsi128_si32 W) 8) 8 = s8 (bsel V s).
Proof.
  intros W V c s HT Hc. destruct HT as [HW HB] eqn:EH.
  rewrite cvt_word8 by assumption.
  pose proof (HB 0 ltac:(lia)) as H. replace (s + 0) with s in H by lia. rewrite <- H.
  unfold signed_last_nbits, s8, bsel, X86Base.byte. simpl.
  change (Z.pow_pos 2 8) with 256. change (Z.pow_pos 2 7) with 128.
  rewrite Z.mod_mod by lia. replace (0 / 4) with 0 by reflexivity. rewrite Z.div_1_r.
  destruct (Coqlib.zlt (Znth 0 W 0 mod 256) 128); destruct (Z.ltb_spec (Znth 0 W 0 mod 256) 128); try lia.
Qed.

Lemma tinv_srli64' : forall W V c s s', mp_tinv W V c s -> c <= s + 8 -> s' = s + 4 -> mp_tinv (x86_mm_srli_epi64 W 32) V c s'.
Proof. intros. subst s'. apply tinv_srli64; assumption. Qed.

Lemma tinv_srli32' : forall W V c s s', mp_tinv W V c s -> c <= s + 4 -> s' = s + 2 -> mp_tinv (x86_mm_srli_epi32 W 16) V c s'.
Proof. intros. subst s'. apply tinv_srli32; assumption. Qed.

Lemma tinv_keep : forall W V c s s', mp_tinv W V c s -> s' = s -> mp_tinv W V c s'.
Proof. intros. subst. assumption. Qed.

Lemma Zlength_tail_s : forall V S, 0 <= S -> Zlength (mp_tail_bytes 1 V S) = S.
Proof. intros. rewrite tail_bytes_s. unfold x86_store_bytes_s. apply Zlength_agen. lia. Qed.

Lemma ch_undef_conv : forall a1 a2 n1 n2, a1 = a2 -> n1 = n2 -> CharArray.undef_full a1 n1 |-- CharArray.undef_full a2 n2.
Proof. intros. subst. entailer!. Qed.

Lemma ch_full_conv : forall a1 a2 n1 n2 L1 L2, a1 = a2 -> n1 = n2 -> L1 = L2 -> CharArray.full a1 n1 L1 |-- CharArray.full a2 n2 L2.
Proof. intros. subst. entailer!. Qed.

Lemma tail_split_iff_s : forall op V S k S', 0 <= S -> 0 <= k -> S' = S + k ->
  CharArray.full op S' (mp_tail_bytes 1 V S') --||--
  CharArray.full op S (mp_tail_bytes 1 V S) ** CharArray.full (op + S * 1) k (agen k (fun j => s8 (bsel V (S + j)))).
Proof.
  intros op V S k S' HS Hk HE. subst S'.
  rewrite (tail_bytes_app_s V S k) by lia.
  apply ch_app_iff; try lia.
  - apply Zlength_tail_s. lia.
  - apply Zlength_agen. lia.
Qed.

Lemma tail_last_iff_s : forall op V S S', 0 <= S -> S' = S + 1 ->
  CharArray.full op S' (mp_tail_bytes 1 V S') --||--
  CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S).
Proof.
  intros op V S S' HS HE.
  pose proof (tail_split_iff_s op V S 1 S' HS ltac:(lia) HE) as [H1 H2]. split.
  - sep_apply H1.
    assert (E : agen 1 (fun j => s8 (bsel V (S + j))) = [s8 (bsel V S)]).
    { unfold agen. simpl. replace (S + 0) with S by lia. reflexivity. }
    rewrite E. sep_apply (ch_full_cell (op + S * 1) (s8 (bsel V S))). cancel.
  - sep_apply (ch_cell_full (op + S * 1) (s8 (bsel V S))).
    assert (E : agen 1 (fun j => s8 (bsel V (S + j))) = [s8 (bsel V S)]).
    { unfold agen. simpl. replace (S + 0) with S by lia. reflexivity. }
    rewrite <- E in *. sep_apply H2. cancel.
Qed.

Lemma ch_undef_split : forall p n, 1 <= n -> CharArray.undef_full p n |-- p # Char |->_ ** CharArray.undef_full (p + 1 * 1) (n - 1).
Proof.
  intros p n Hn.
  pose proof (CharArray.undef_full_split_to_undef_full p 1 n ltac:(lia)) as SP.
  rewrite x86_sz_char in SP.
  sep_apply SP. sep_apply (ch_undef_cell p). cancel. try apply derivable1_refl.
Qed.

Lemma st_last_merge_s : forall (F : Assertion) op V S S', 0 <= S -> S' = S + 1 ->
  F ** CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S) |-- F ** CharArray.full op S' (mp_tail_bytes 1 V S').
Proof.
  intros F op V S S' HS HE.
  pose proof (tail_last_iff_s op V S S' HS HE) as [_ H2].
  assert (EQ : (F ** CharArray.full op S (mp_tail_bytes 1 V S)) ** (op + S * 1) # Char |-> s8 (bsel V S) --||--
               F ** (CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S))).
  { split; entailer!. }
  rewrite EQ. sep_apply H2. cancel.
Qed.

Lemma sl8_ul8 : forall x, signed_last_nbits (unsigned_last_nbits x 8) 8 = signed_last_nbits x 8.
Proof.
  intros x. unfold signed_last_nbits, unsigned_last_nbits.
  change (2 ^ 8) with 256. rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma store1_s' : forall W V c s, mp_tinv W V c s -> s + 1 <= c ->
  signed_last_nbits (x86_mm_cvtsi128_si32 W) 8 = s8 (bsel V s).
Proof. intros. rewrite <- sl8_ul8. apply store1_s with (c := c); assumption. Qed.

Lemma st_keep_s : forall op V S S' m, S' = S ->
  CharArray.full op S (mp_tail_bytes 1 V S) ** CharArray.undef_full (op + S * 1) (m - S) |--
  CharArray.full op S' (mp_tail_bytes 1 V S') ** CharArray.undef_full (op + S' * 1) (m - S').
Proof. intros. subst S'. entailer!. Qed.

Lemma st_last_s : forall op V S S' m, 0 <= S -> S' = S + 1 ->
  CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S) **
  CharArray.undef_full (op + S * 1 + 1 * 1) (m - S - 1) |--
  CharArray.full op S' (mp_tail_bytes 1 V S') ** CharArray.undef_full (op + S' * 1) (m - S').
Proof.
  intros op V S S' m HS HE.
  pose proof (tail_last_iff_s op V S S' HS HE) as [_ H2].
  assert (EQ : CharArray.undef_full (op + S * 1 + 1 * 1) (m - S - 1) |-- CharArray.undef_full (op + S' * 1) (m - S')).
  { apply ch_undef_conv; lia. }
  sep_apply EQ.
  assert (EQ2 : CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S) |-- CharArray.full op S' (mp_tail_bytes 1 V S')) by exact H2.
  sep_apply EQ2. cancel.
Qed.

Lemma st_last_s' : forall op V S S' m, 0 <= S -> S' = S + 1 ->
  CharArray.full op S (mp_tail_bytes 1 V S) ** ((op + S * 1) # Char |-> s8 (bsel V S) **
  CharArray.undef_full (op + S * 1 + 1 * 1) (m - S - 1)) |--
  CharArray.full op S' (mp_tail_bytes 1 V S') ** CharArray.undef_full (op + S' * 1) (m - S').
Proof.
  intros op V S S' m HS HE.
  assert (EQ : CharArray.full op S (mp_tail_bytes 1 V S) ** ((op + S * 1) # Char |-> s8 (bsel V S) **
    CharArray.undef_full (op + S * 1 + 1 * 1) (m - S - 1)) --||--
    CharArray.full op S (mp_tail_bytes 1 V S) ** (op + S * 1) # Char |-> s8 (bsel V S) **
    CharArray.undef_full (op + S * 1 + 1 * 1) (m - S - 1)) by (split; entailer!).
  rewrite EQ. apply st_last_s; assumption.
Qed.

Lemma tinv_ge : forall W V c s s', mp_tinv W V c s -> c <= s' -> mp_tinv W V c s'.
Proof. intros W V c s s' [H1 H2] Hc. split; [assumption|]. intros k Hk. lia. Qed.
