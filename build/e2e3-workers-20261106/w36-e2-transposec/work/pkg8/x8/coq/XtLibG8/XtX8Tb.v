(* Tail of the x8 unit: byte semantics of the register states between the blocks bh & 8, bh & 4, bh & 2, bh & 1 and of what the stores write. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas.
From XtLib Require Import XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From XtLibG8 Require Import XtX8Net XtX8Chain XtX8ChainW XtX8Sh XtX8Tl.
Import ListNotations.
Local Open Scope Z_scope.

Definition lane_ok (R : list Z) : Prop := forall j, 0 <= j < 4 -> 0 <= Znth j R 0 < M32.

Lemma pk4_ok : forall a b c d, 0 <= pk4 a b c d < M32.
Proof.
  intros. unfold pk4, M32.
  pose proof (Z.mod_pos_bound a 256 ltac:(lia)). pose proof (Z.mod_pos_bound b 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound c 256 ltac:(lia)). pose proof (Z.mod_pos_bound d 256 ltac:(lia)). lia.
Qed.

Lemma pk2_ok : forall a b, 0 <= pk2 a b < M32.
Proof.
  intros. unfold pk2, M32.
  pose proof (Z.mod_pos_bound a 65536 ltac:(lia)). pose proof (Z.mod_pos_bound b 65536 ltac:(lia)). lia.
Qed.

Lemma lane_ok_load : forall T i, lane_ok (x86_mm_loadu_si128_b T i).
Proof. intros T i j Hj. unfold x86_mm_loadu_si128_b. rewrite Znth_agen by lia. unfold x86_word_b. apply pk4_ok. Qed.

Ltac lane_agen := intros ? ? j Hj; unfold lane_ok in *; match goal with |- context [agen] => idtac | _ => idtac end.

Lemma lane_ok_s3 : forall R j, lane_ok (xt_s3 R j).
Proof.
  intros R j k Hk. unfold xt_s3. destruct (j mod 2 =? 0);
  (try unfold x86_mm_unpacklo_epi8); (try unfold x86_mm_unpackhi_epi8); rewrite Znth_agen by lia; apply pk4_ok.
Qed.

Lemma lane_ok_s2 : forall R j, lane_ok (xt_s2 R j).
Proof.
  intros R j k Hk. unfold xt_s2. cbv zeta. destruct (j mod 2 =? 0);
  (try unfold x86_mm_unpacklo_epi16); (try unfold x86_mm_unpackhi_epi16); rewrite Znth_agen by lia; apply pk2_ok.
Qed.

Lemma d2a : forall k : Z, 0 <= k < 4 -> 0 <= k / 2 < 2.
Proof. intros k H. split; [ apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia ]. Qed.

Lemma lane_ok_s1 : forall R j, lane_ok (xt_s1 R j).
Proof.
  intros R j k Hk. unfold xt_s1. cbv zeta. destruct (j mod 2 =? 0);
  (try unfold x86_mm_unpacklo_epi32); (try unfold x86_mm_unpackhi_epi32); rewrite Znth_agen by lia;
  destruct (k mod 2 =? 0); (refine (lane_ok_s2 _ _ _ _); [ pose proof (d2a k Hk); lia ]).
Qed.

Lemma lane_ok_s0 : forall R j, lane_ok (xt_s0 R j).
Proof.
  intros R j k Hk. unfold xt_s0. cbv zeta. destruct (j mod 2 =? 0);
  (try unfold x86_mm_unpacklo_epi64); (try unfold x86_mm_unpackhi_epi64); rewrite Znth_agen by lia;
  destruct (k <? 2) eqn:E2; (first [ apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2 ]); (refine (lane_ok_s1 _ _ _ _); [ lia ]).
Qed.

Lemma lane_ok_nw : forall L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 c, lane_ok (xt_nw L0 L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 L13 L14 L15 c).
Proof. intros. unfold xt_nw. apply lane_ok_s0. Qed.

Lemma lane_ok_nwT : forall IN gb irow IS bh U c, lane_ok (xt_nwT IN gb irow IS bh U c).
Proof. intros. unfold xt_nwT. apply lane_ok_nw. Qed.

(* the register after the blocks *)
Lemma xb_R1 : forall b8 V m, 0 <= m < 8 -> xb (xt_R1 b8 V) m = xb V (m + (if b8 =? 0 then 0 else 8)).
Proof.
  intros b8 V m Hm. unfold xt_R1. destruct (b8 =? 0) eqn:E; [ f_equal; lia | ].
  unfold xb, x86_mm_unpackhi_epi64. rewrite Znth_agen by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (m / 4 <? 2 = true) by (apply Z.ltb_lt; apply Z.div_lt_upper_bound; lia). rewrite H.
  f_equal; [ f_equal | ]; [ | ].
  - replace (m + 8) with (m + 2 * 4) by lia. rewrite Z.div_add by lia. lia.
  - replace (m + 8) with (m + 2 * 4) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lane_ok_R1 : forall b8 V, lane_ok V -> lane_ok (xt_R1 b8 V).
Proof.
  intros b8 V H j Hj. unfold xt_R1. destruct (b8 =? 0); [ apply H; lia | ].
  unfold x86_mm_unpackhi_epi64. rewrite Znth_agen by lia. destruct (j <? 2) eqn:E2; (first [ apply Z.ltb_lt in E2 | apply Z.ltb_ge in E2 ]); apply H; lia.
Qed.

Lemma srli64_lane0 : forall R, 0 <= Znth 0 R 0 < M32 -> 0 <= Znth 1 R 0 < M32 -> Znth 0 (x86_mm_srli_epi64 R 32) 0 = Znth 1 R 0.
Proof.
  intros R H0 H1. unfold x86_mm_srli_epi64. rewrite Znth_agen by lia. cbv zeta.
  change (0 / 2) with 0. change (2 * 0) with 0. change (0 + 1) with 1. change (0 mod 2 =? 0) with true. change (32 <? 64) with true.
  cbv iota.
  assert (Hr : (Znth 0 R 0 + M32 * Znth 1 R 0) / 2 ^ 32 = Znth 1 R 0).
  { replace (2 ^ 32) with M32 by reflexivity. replace (Znth 0 R 0 + M32 * Znth 1 R 0) with (Znth 0 R 0 + Znth 1 R 0 * M32) by ring.
    rewrite Z.div_add by (unfold M32; lia). rewrite (Z.div_small (Znth 0 R 0) M32) by lia. lia. }
  rewrite Hr. apply Z.mod_small. exact H1.
Qed.

Lemma xb_R2 : forall b8 b4 V m, lane_ok V -> 0 <= m < 4 -> xb (xt_R2 b8 b4 V) m = xb (xt_R1 b8 V) (m + (if b4 =? 0 then 0 else 4)).
Proof.
  intros b8 b4 V m HL Hm. unfold xt_R2. cbv zeta. destruct (b4 =? 0) eqn:E; [ f_equal; lia | ].
  pose proof (lane_ok_R1 b8 V HL) as H1.
  unfold xb. rewrite (Z.div_small m 4) by lia. rewrite (Z.mod_small m 4) by lia.
  rewrite (srli64_lane0 (xt_R1 b8 V) (H1 0 ltac:(lia)) (H1 1 ltac:(lia))).
  replace ((m + 4) / 4) with 1 by (apply Z.div_unique_pos with (r := m); lia).
  replace ((m + 4) mod 4) with m by (apply Z.mod_unique_pos with (q := 1); lia). reflexivity.
Qed.

Lemma xb_R3 : forall b8 b4 b2 V m, 0 <= m < 2 -> xb (xt_R3 b8 b4 b2 V) m = xb (xt_R2 b8 b4 V) (m + (if b2 =? 0 then 0 else 2)).
Proof.
  intros b8 b4 b2 V m Hm. unfold xt_R3. cbv zeta. destruct (b2 =? 0) eqn:E; [ f_equal; lia | ].
  unfold xb. rewrite (Z.div_small m 4) by lia. rewrite (Z.mod_small m 4) by lia.
  unfold x86_mm_srli_epi32, lw1. rewrite Znth_agen by lia.
  unfold l_srli_epi32. change (16 <? 32) with true. cbv iota.
  replace ((m + 2) / 4) with 0 by (apply Z.div_unique_pos with (r := m + 2); lia).
  replace ((m + 2) mod 4) with (m + 2) by (apply Z.mod_unique_pos with (q := 0); lia).
  unfold byte. rewrite Z.div_div by (try apply Z.pow_pos_nonneg; lia).
  f_equal. f_equal. replace (m + 2) with (m + 2) by lia.
  replace (2 ^ 16 * 256 ^ m) with (256 ^ (m + 2)) by (assert (m = 0 \/ m = 1) as [-> | ->] by lia; reflexivity).
  reflexivity.
Qed.
