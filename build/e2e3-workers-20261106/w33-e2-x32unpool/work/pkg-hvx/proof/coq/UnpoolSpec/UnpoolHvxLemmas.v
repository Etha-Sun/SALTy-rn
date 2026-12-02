(* Lemmas of the HVX unit: the register after Q6_V_vsplat_R, read as 32-bit words, is `rep fill`. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Import ListNotations.
From HvxLib Require Import HvxModel HvxExt.
Require Import UnpoolSpec.UnpoolSpec.
Require Import UnpoolSpec.UnpoolLemmas.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma shift_mod : forall x s K, 0 < s -> 4294967296 = s * (256 * K) ->
  (x / s) mod 256 = ((x mod 4294967296) / s) mod 256.
Proof.
  intros x s K Hs HK.
  set (y := x mod 4294967296). set (q := x / 4294967296).
  assert (D : x = 4294967296 * q + y) by (unfold y, q; apply Z.div_mod; lia).
  assert (E : K * q * 256 * s = 4294967296 * q) by (rewrite HK; ring).
  assert (Hx : x = y + (K * q * 256) * s) by lia.
  rewrite Hx at 1.
  rewrite Z.div_add by lia.
  rewrite Z.mod_add by lia.
  reflexivity.
Qed.

Lemma u32_byte_mod32 : forall x k, 0 <= k < 4 -> u32_byte x k = u32_byte (x mod 4294967296) k.
Proof.
  intros x k Hk.
  assert (Hc : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  destruct Hc as [E|[E|[E|E]]]; subst k; rewrite ?u32_byte_0, ?u32_byte_1, ?u32_byte_2, ?u32_byte_3.
  - pose proof (shift_mod x 1 16777216 ltac:(lia) ltac:(lia)) as H. rewrite !Z.div_1_r in H. exact H.
  - exact (shift_mod x 256 65536 ltac:(lia) ltac:(lia)).
  - exact (shift_mod x 65536 256 ltac:(lia) ltac:(lia)).
  - exact (shift_mod x 16777216 1 ltac:(lia) ltac:(lia)).
Qed.

Lemma mod4 : forall j r, 0 <= r < 4 -> (4 * j + r) mod 4 = r.
Proof.
  intros j r Hr. replace (4 * j + r) with (r + j * 4) by ring.
  rewrite Z.mod_add by lia. apply Z.mod_small; lia.
Qed.

Lemma hvx_word_vsplat : forall x j, 0 <= j < 32 -> hvx_word (hvx_vsplat x) j = x mod 4294967296.
Proof.
  intros x j Hj.
  unfold hvx_word, hvx_vsplat.
  rewrite (Znth_hgen 128 _ (4 * j) 0 ltac:(lia)).
  rewrite (Znth_hgen 128 _ (4 * j + 1) 0 ltac:(lia)).
  rewrite (Znth_hgen 128 _ (4 * j + 2) 0 ltac:(lia)).
  rewrite (Znth_hgen 128 _ (4 * j + 3) 0 ltac:(lia)).
  assert (E0 : (4 * j) mod 4 = 0) by (rewrite Z.mul_comm; apply Z.mod_mul; lia).
  assert (E1 : (4 * j + 1) mod 4 = 1) by apply (mod4 j 1 ltac:(lia)).
  assert (E2 : (4 * j + 2) mod 4 = 2) by apply (mod4 j 2 ltac:(lia)).
  assert (E3 : (4 * j + 3) mod 4 = 3) by apply (mod4 j 3 ltac:(lia)).
  rewrite E0, E1, E2, E3.
  rewrite (u32_byte_mod32 x 0 ltac:(lia)), (u32_byte_mod32 x 1 ltac:(lia)), (u32_byte_mod32 x 2 ltac:(lia)), (u32_byte_mod32 x 3 ltac:(lia)).
  apply word_of_u32_bytes.
  unfold M32. pose proof (Z.mod_pos_bound x 4294967296 ltac:(lia)). lia.
Qed.

Lemma Znth_ext_L : forall (l1 l2 : list Z), Zlength l1 = Zlength l2 -> (forall i, 0 <= i < Zlength l1 -> Znth i l1 0 = Znth i l2 0) -> l1 = l2.
Proof.
  intros l1 l2 HL H.
  apply (nth_ext _ _ 0 0).
  - rewrite !Zlength_correct in HL. lia.
  - intros i Hi.
    assert (Hz : 0 <= Z.of_nat i < Zlength l1) by (rewrite Zlength_correct; lia).
    specialize (H _ Hz). unfold Znth in H. rewrite !Nat2Z.id in H. exact H.
Qed.

Lemma Znth_rep : forall v m i, 0 <= i < m -> Znth i (rep v m) 0 = v mod 4294967296.
Proof.
  intros v m i Hi. unfold rep, Znth.
  assert (Hn : (Z.to_nat i < Z.to_nat m)%nat) by lia.
  destruct (Z.to_nat m) as [|n] eqn:E; [lia|].
  rewrite (nth_indep _ 0 (v mod 4294967296)) by (rewrite repeat_length; lia).
  apply nth_repeat.
Qed.

Lemma Zlength_rep : forall v m, 0 <= m -> Zlength (rep v m) = m.
Proof. intros v m Hm. unfold rep. rewrite Zlength_correct, repeat_length. lia. Qed.

Lemma hvx_words_vsplat : forall x, hvx_words (hvx_vsplat x) = rep x 32.
Proof.
  intros x. apply Znth_ext_L.
  - rewrite Zlength_hvx_words, Zlength_rep by lia. reflexivity.
  - intros i Hi. rewrite Zlength_hvx_words in Hi.
    rewrite Znth_rep by lia.
    unfold hvx_words. rewrite (Znth_hgen 32 _ i 0 ltac:(lia)). apply hvx_word_vsplat. lia.
Qed.

Lemma hvx_store_u32_vsplat : forall x, hvx_store_u32 (hvx_vsplat x) = rep x 32.
Proof. intros x. unfold hvx_store_u32. apply hvx_words_vsplat. Qed.

Lemma hvx_vstu_words_vsplat : forall n x, 0 <= n -> n <= 128 -> hvx_vstu_words n (hvx_vsplat x) = rep x (n / 4).
Proof.
  intros n x H0 H1. unfold hvx_vstu_words. rewrite hvx_words_vsplat.
  assert (Hq : 0 <= n / 4 <= 32) by (split; [apply Z.div_pos; lia | apply Z.div_le_upper_bound; lia]).
  assert (HL32 : Zlength (rep x 32) = 32) by (apply Zlength_rep; lia).
  assert (HL : Zlength (sublist 0 (n / 4) (rep x 32)) = n / 4) by (rewrite Zlength_sublist0; [reflexivity | rewrite HL32; lia]).
  apply Znth_ext_L.
  - rewrite HL. rewrite Zlength_rep by lia. reflexivity.
  - intros i Hi. rewrite HL in Hi.
    rewrite Znth_sublist by (rewrite ?HL32; lia).
    rewrite Z.add_0_r. rewrite Znth_rep by lia. rewrite Znth_rep by lia. reflexivity.
Qed.

(* the vstu call: n = c * sizeof(UINT) bytes, quotient and remainder are the C (truncating) operations; c < 32 *)
Ltac vc_vstu :=
  repeat split; rewrite ?sizeof_uint; try rewrite Z.quot_mul by lia; try rewrite Z.rem_mul by lia; try lia.

Require Import UnpoolSpec.UnTac.
Ltac vc_loop_h := repeat (first [ solve [ repeat split; lia ] | solve [ vc_vsl ] | solve [ vc_land2 ] | solve [ cancel ] | solve [ vc_vstu ] ]).
