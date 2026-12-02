(* Tail of the x16 SSE2 kernel: colok after _mm_unpackhi_epi64(v, v) and _mm_srli_epi64(v, 32); the bytes written by the stores. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col XtX86Col2.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From SimpleC.SL Require Export Mem SeparationLogic.
Import ListNotations.
Local Open Scope Z_scope.

Lemma xt_colok_hi : forall IN IS jc irow n R, 4 <= n <= 8 -> xt_colok IN IS jc irow n R = 1 ->
  xt_colok IN IS jc (irow + 4) (n - 4) (x86_mm_unpackhi_epi64 R R) = 1.
Proof.
  intros IN IS jc irow n R Hn H.
  apply xt_colok_intro; [lia | | ].
  - apply lokb_hi64; exact (xt_colok_elim_lok _ _ _ _ _ _ H).
  - intros m Hm. rewrite unpackhi_epi64_xb by lia.
    assert (Hlt : (m <? 8) = true) by (apply Z.ltb_lt; lia). rewrite Hlt.
    rewrite (xt_colok_elim_bytes IN IS jc irow n R ltac:(lia) H (m + 8) ltac:(lia)).
    assert (E1 : (m + 8) / 2 = m / 2 + 4) by (replace (m + 8) with (m + 4 * 2) by lia; rewrite Z.div_add by lia; lia).
    assert (E2 : (m + 8) mod 2 = m mod 2) by (replace (m + 8) with (m + 4 * 2) by lia; rewrite Z.mod_add by lia; lia).
    rewrite E1, E2. f_equal. ring.
Qed.

Lemma srli32_lane : forall R j, xt_lokb R = true -> 0 <= j < 4 ->
  Znth j (x86_mm_srli_epi64 R 32) 0 = (if j mod 2 =? 0 then Znth (2 * (j / 2) + 1) R 0 else 0).
Proof.
  intros R j H Hj. unfold x86_mm_srli_epi64. rewrite Znth_agen by lia. cbv zeta.
  pose proof (Z.div_mod j 2 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound j 2 ltac:(lia)) as Hmb.
  assert (Hq0 : 0 <= j / 2) by (apply Z.div_pos; lia).
  assert (Hq1 : j / 2 < 2) by (apply Z.div_lt_upper_bound; lia).
  pose proof (lokb_nth R (2 * (j / 2)) H ltac:(lia)) as H0. pose proof (lokb_nth R (2 * (j / 2) + 1) H ltac:(lia)) as H1.
  assert (Hq : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> (a + M32 * b) / 2 ^ 32 = b).
  { intros a b Ha Hb. change (2 ^ 32) with M32. unfold M32. rewrite Z.mul_comm. rewrite Z.div_add by lia. rewrite (Z.div_small a) by lia. lia. }
  assert (Hm : forall b, 0 <= b < 4294967296 -> b mod M32 = b) by (intros b Hb; unfold M32; apply Z.mod_small; lia).
  assert (Hd : forall b, 0 <= b < 4294967296 -> b / M32 = 0) by (intros b Hb; unfold M32; apply Z.div_small; lia).
  assert (Hlt : (32 <? 64) = true) by reflexivity. rewrite Hlt.
  rewrite (Hq _ _ H0 H1).
  destruct (j mod 2 =? 0); [apply Hm | apply Hd]; exact H1.
Qed.

Lemma xb_srli32 : forall R m, xt_lokb R = true -> 0 <= m < 4 -> xb (x86_mm_srli_epi64 R 32) m = xb R (m + 4).
Proof.
  intros R m H Hm. unfold xb.
  assert (E0 : m / 4 = 0) by (apply Z.div_small; lia).
  assert (E1 : (m + 4) / 4 = 1) by (replace (m + 4) with (m + 1 * 4) by lia; rewrite Z.div_add by lia; lia).
  assert (E2 : (m + 4) mod 4 = m mod 4) by (replace (m + 4) with (m + 1 * 4) by lia; rewrite Z.mod_add by lia; lia).
  rewrite E0, E1, E2. rewrite srli32_lane by (first [exact H | lia]). reflexivity.
Qed.

Lemma xt_colok_srl : forall IN IS jc irow n R, 2 <= n <= 3 -> xt_colok IN IS jc irow n R = 1 ->
  xt_colok IN IS jc (irow + 2) (n - 2) (x86_mm_srli_epi64 R 32) = 1.
Proof.
  intros IN IS jc irow n R Hn H.
  pose proof (xt_colok_elim_lok _ _ _ _ _ _ H) as Hl.
  apply xt_colok_intro; [lia | | ].
  - apply lokb_intro.
    + apply Zlength_agen; lia.
    + intros j Hj. rewrite srli32_lane by (first [exact Hl | lia]) .
      destruct (j mod 2 =? 0); [| lia]. apply lokb_nth; [exact Hl | ].
      pose proof (Z.div_mod j 2 ltac:(lia)). pose proof (Z.mod_pos_bound j 2 ltac:(lia)).
      assert (Hq0 : 0 <= j / 2) by (apply Z.div_pos; lia).
      assert (Hq1 : j / 2 < 2) by (apply Z.div_lt_upper_bound; lia). lia.
  - intros m Hm. rewrite xb_srli32 by (first [exact Hl | lia]).
    rewrite (xt_colok_elim_bytes IN IS jc irow n R ltac:(lia) H (m + 4) ltac:(lia)).
    assert (E1 : (m + 4) / 2 = m / 2 + 2) by (replace (m + 4) with (m + 2 * 2) by lia; rewrite Z.div_add by lia; lia).
    assert (E2 : (m + 4) mod 2 = m mod 2) by (replace (m + 4) with (m + 2 * 2) by lia; rewrite Z.mod_add by lia; lia).
    rewrite E1, E2. f_equal. ring.
Qed.
