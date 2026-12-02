(* The bytes that the stores of the x16 SSE2 kernel write, and the bit tricks of round_down_po2. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col XtX86Col2 XtX86Col3.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From SimpleC.SL Require Export Mem SeparationLogic.
Import ListNotations.
Local Open Scope Z_scope.


Lemma xt_store16 : forall IN IS jc irow R, xt_colok IN IS jc irow 8 R = 1 -> x86_store_bytes_u R 16 = xt_col IN IS jc irow 8.
Proof.
  intros IN IS jc irow R H. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. unfold xt_col. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia. rewrite x86_store_bytes_u_Znth by lia.
    unfold xt_col. rewrite Znth_xt_gen by lia. apply (xt_colok_elim_bytes IN IS jc irow 8 R ltac:(lia) H); lia.
Qed.

Lemma xt_store8 : forall IN IS jc irow n R, 4 <= n <= 8 -> xt_colok IN IS jc irow n R = 1 ->
  x86_store_bytes_u R 8 = xt_col IN IS jc irow 4.
Proof.
  intros IN IS jc irow n R Hn H. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. unfold xt_col. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia. rewrite x86_store_bytes_u_Znth by lia.
    unfold xt_col. rewrite Znth_xt_gen by lia. apply (xt_colok_elim_bytes IN IS jc irow n R ltac:(lia) H); lia.
Qed.

(* the 32 / 16 bit scalar stores *)
Lemma unsigned_last_nbits_s32 : forall x, 0 <= x < 4294967296 -> unsigned_last_nbits (s32 x) 32 = x.
Proof.
  intros x Hx. unfold unsigned_last_nbits, s32. change (2 ^ 32) with 4294967296.
  destruct (Z.ltb_spec x 2147483648).
  - apply Z.mod_small. lia.
  - replace (x - M32) with (x + (-1) * 4294967296) by (unfold M32; lia). rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma unsigned_last_nbits_s32_16 : forall x, 0 <= x < 4294967296 -> unsigned_last_nbits (s32 x) 16 = x mod 65536.
Proof.
  intros x Hx. unfold unsigned_last_nbits, s32. change (2 ^ 16) with 65536.
  destruct (Z.ltb_spec x 2147483648).
  - reflexivity.
  - replace (x - M32) with (x + (-65536) * 65536) by (unfold M32; lia). rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma xt_store4 : forall IN IS jc irow n R, 2 <= n <= 8 -> xt_colok IN IS jc irow n R = 1 -> xt_s4 R = xt_col IN IS jc irow 2.
Proof.
  intros IN IS jc irow n R Hn H. pose proof (xt_colok_elim_lok _ _ _ _ _ _ H) as Hl.
  pose proof (lokb_nth R 0 Hl ltac:(lia)) as H0.
  unfold xt_s4, x86_mm_cvtsi128_si32. rewrite unsigned_last_nbits_s32 by exact H0.
  apply xt_gen_ext.
  - unfold le_bytes_u. rewrite Zlength_cagen by lia. unfold xt_col. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia.
    unfold le_bytes_u. change (cagen 4 _) with (agen 4 (fun k => (Znth 0 R 0 / 256 ^ k) mod 256)). rewrite Znth_agen by lia.
    unfold xt_col. rewrite Znth_xt_gen by lia.
    rewrite <- (xt_colok_elim_bytes IN IS jc irow n R ltac:(lia) H m ltac:(lia)).
    unfold xb, X86Base.byte. assert (E : m / 4 = 0) by (apply Z.div_small; lia). assert (E2 : m mod 4 = m) by (apply Z.mod_small; lia).
    rewrite E, E2. reflexivity.
Qed.

Lemma xt_store2 : forall IN IS jc irow n R, 1 <= n <= 8 -> xt_colok IN IS jc irow n R = 1 -> xt_s2 R = xt_col IN IS jc irow 1.
Proof.
  intros IN IS jc irow n R Hn H. pose proof (xt_colok_elim_lok _ _ _ _ _ _ H) as Hl.
  pose proof (lokb_nth R 0 Hl ltac:(lia)) as H0.
  unfold xt_s2, x86_mm_cvtsi128_si32. rewrite unsigned_last_nbits_s32_16 by exact H0.
  apply xt_gen_ext.
  - unfold le_bytes_u. rewrite Zlength_cagen by lia. unfold xt_col. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia.
    unfold le_bytes_u. change (cagen 2 _) with (agen 2 (fun k => (Znth 0 R 0 mod 65536 / 256 ^ k) mod 256)). rewrite Znth_agen by lia.
    unfold xt_col. rewrite Znth_xt_gen by lia.
    rewrite <- (xt_colok_elim_bytes IN IS jc irow n R ltac:(lia) H m ltac:(lia)).
    unfold xb, X86Base.byte. assert (E : m / 4 = 0) by (apply Z.div_small; lia). assert (E2 : m mod 4 = m) by (apply Z.mod_small; lia).
    rewrite E, E2.
    assert (m = 0 \/ m = 1) as [-> | ->] by lia.
    + rewrite !Z.pow_0_r, !Z.div_1_r. apply zA.
    + rewrite !Z.pow_1_r. apply zB.
Qed.

(* round_down_po2 *)
Lemma xt_land_neg_pow : forall n k, 0 <= k -> Z.land n (- 2 ^ k) = n - n mod 2 ^ k.
Proof.
  intros n k Hk.
  assert (Hp : 0 < 2 ^ k) by (apply Z.pow_pos_nonneg; lia).
  assert (E : - 2 ^ k = Z.lnot (Z.ones k)).
  { rewrite Z.ones_equiv. unfold Z.lnot. lia. }
  rewrite E, <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia.
  pose proof (Z.div_mod n (2 ^ k) ltac:(lia)).
  lia.
Qed.

Lemma xt_rd_land : forall n q, (q - 2) * (q - 8) = 0 -> 2 <= q -> q <= 8 -> Z.land n (- q) = xt_rd n q.
Proof.
  intros n q H H1 H2. unfold xt_rd.
  assert (q = 2 \/ q = 8) as [-> | ->] by nia.
  - exact (xt_land_neg_pow n 1 ltac:(lia)).
  - exact (xt_land_neg_pow n 3 ltac:(lia)).
Qed.
