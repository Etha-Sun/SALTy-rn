(* The flag xt_colok and the 8x8 unpack network of the x16 SSE2 kernel. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.

Lemma xt_colok_elim_lok : forall IN is jc irow n R, xt_colok IN is jc irow n R = 1 -> xt_lokb R = true.
Proof. intros IN is jc irow n R H. unfold xt_colok in H. destruct (xt_lokb R); [reflexivity | discriminate]. Qed.

Lemma xt_colok_elim_bytes : forall IN is jc irow n R, 0 <= n <= 8 -> xt_colok IN is jc irow n R = 1 ->
  forall m, 0 <= m < 2 * n -> xb R m = Znth ((irow + m / 2) * is + 2 * jc + m mod 2) IN 0.
Proof.
  intros IN is jc irow n R Hn H m Hm. unfold xt_colok in H.
  destruct (xt_lokb R); [| discriminate].
  destruct (list_eq_dec Z.eq_dec (sublist 0 (2 * n) (x86_store_bytes_u R 16)) (xt_col IN is jc irow n)) as [E | E]; [| discriminate].
  assert (Hm' := f_equal (fun l => Znth m l 0) E). cbn beta in Hm'.
  rewrite Znth_sublist in Hm' by lia.
  rewrite Z.add_0_r in Hm'. rewrite x86_store_bytes_u_Znth in Hm' by lia.
  unfold xt_col in Hm'. rewrite Znth_xt_gen in Hm' by lia. exact Hm'.
Qed.

Lemma xt_colok_intro : forall IN is jc irow n R, 0 <= n <= 8 -> xt_lokb R = true ->
  (forall m, 0 <= m < 2 * n -> xb R m = Znth ((irow + m / 2) * is + 2 * jc + m mod 2) IN 0) -> xt_colok IN is jc irow n R = 1.
Proof.
  intros IN is jc irow n R Hn Hl H. unfold xt_colok. rewrite Hl.
  assert (HL1 : Zlength (sublist 0 (2 * n) (x86_store_bytes_u R 16)) = 2 * n).
  { rewrite Zlength_sublist by (rewrite Zlength_x86_store_bytes_u; lia). lia. }
  assert (HL2 : Zlength (xt_col IN is jc irow n) = 2 * n) by (unfold xt_col; apply Zlength_xt_gen; lia).
  destruct (list_eq_dec Z.eq_dec (sublist 0 (2 * n) (x86_store_bytes_u R 16)) (xt_col IN is jc irow n)) as [E | E]; [reflexivity |].
  exfalso. apply E. apply xt_gen_ext; [lia |].
  intros k Hk. rewrite HL1 in Hk. rewrite Znth_sublist by lia.
  rewrite Z.add_0_r. rewrite x86_store_bytes_u_Znth by lia.
  unfold xt_col. rewrite Znth_xt_gen by lia. apply H. lia.
Qed.

(* ---------------- the 8x8 halfword transpose network (the C code of the kernel, register by register) ---------------- *)
Definition xn2 (L : Z -> list Z) (k : Z) : list Z :=
  if k =? 0 then x86_mm_unpacklo_epi16 (L 0) (L 1) else if k =? 1 then x86_mm_unpackhi_epi16 (L 0) (L 1)
  else if k =? 2 then x86_mm_unpacklo_epi16 (L 2) (L 3) else if k =? 3 then x86_mm_unpackhi_epi16 (L 2) (L 3)
  else if k =? 4 then x86_mm_unpacklo_epi16 (L 4) (L 5) else if k =? 5 then x86_mm_unpackhi_epi16 (L 4) (L 5)
  else if k =? 6 then x86_mm_unpacklo_epi16 (L 6) (L 7) else x86_mm_unpackhi_epi16 (L 6) (L 7).

Definition xn1 (L : Z -> list Z) (k : Z) : list Z :=
  if k =? 0 then x86_mm_unpacklo_epi32 (xn2 L 0) (xn2 L 2) else if k =? 1 then x86_mm_unpackhi_epi32 (xn2 L 0) (xn2 L 2)
  else if k =? 2 then x86_mm_unpacklo_epi32 (xn2 L 1) (xn2 L 3) else if k =? 3 then x86_mm_unpackhi_epi32 (xn2 L 1) (xn2 L 3)
  else if k =? 4 then x86_mm_unpacklo_epi32 (xn2 L 4) (xn2 L 6) else if k =? 5 then x86_mm_unpackhi_epi32 (xn2 L 4) (xn2 L 6)
  else if k =? 6 then x86_mm_unpacklo_epi32 (xn2 L 5) (xn2 L 7) else x86_mm_unpackhi_epi32 (xn2 L 5) (xn2 L 7).

Definition xn0 (L : Z -> list Z) (k : Z) : list Z :=
  if k =? 0 then x86_mm_unpacklo_epi64 (xn1 L 0) (xn1 L 4) else if k =? 1 then x86_mm_unpackhi_epi64 (xn1 L 0) (xn1 L 4)
  else if k =? 2 then x86_mm_unpacklo_epi64 (xn1 L 1) (xn1 L 5) else if k =? 3 then x86_mm_unpackhi_epi64 (xn1 L 1) (xn1 L 5)
  else if k =? 4 then x86_mm_unpacklo_epi64 (xn1 L 2) (xn1 L 6) else if k =? 5 then x86_mm_unpackhi_epi64 (xn1 L 2) (xn1 L 6)
  else if k =? 6 then x86_mm_unpacklo_epi64 (xn1 L 3) (xn1 L 7) else x86_mm_unpackhi_epi64 (xn1 L 3) (xn1 L 7).

Ltac net_cbn := cbn -[xb x86_mm_unpacklo_epi16 x86_mm_unpackhi_epi16 x86_mm_unpacklo_epi32 x86_mm_unpackhi_epi32 x86_mm_unpacklo_epi64 x86_mm_unpackhi_epi64].
Ltac net_step :=
  repeat (first [ rewrite unpacklo_epi16_xb by (cbn; lia) | rewrite unpackhi_epi16_xb by (cbn; lia)
                | rewrite unpacklo_epi32_xb by (cbn; lia) | rewrite unpackhi_epi32_xb by (cbn; lia)
                | rewrite unpacklo_epi64_xb by (cbn; lia) | rewrite unpackhi_epi64_xb by (cbn; lia) ]; net_cbn).

Lemma xt_net_xb : forall c m (L : Z -> list Z), 0 <= c < 8 -> 0 <= m < 16 -> xb (xn0 L c) m = xb (L (m / 2)) (2 * c + m mod 2).
Proof.
  intros c m L Hc Hm.
  assert (c = 0 \/ c = 1 \/ c = 2 \/ c = 3 \/ c = 4 \/ c = 5 \/ c = 6 \/ c = 7) as Hcc by lia.
  xb_case m; destruct Hcc as [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]; unfold xn0, xn1, xn2; net_cbn; net_step; try reflexivity.
Qed.

(* ---------------- loaded rows ---------------- *)
Lemma dg_mod : forall a Q, 0 <= a < 256 -> (a + 256 * Q) mod 256 = a.
Proof. intros. rewrite Z.mul_comm. rewrite Z.mod_add by lia. apply Z.mod_small. lia. Qed.

Lemma dg_div : forall a Q, 0 <= a < 256 -> (a + 256 * Q) / 256 = Q.
Proof. intros. rewrite Z.mul_comm. rewrite Z.div_add by lia. rewrite (Z.div_small a 256) by lia. lia. Qed.

Lemma byte_digits : forall a0 a1 a2 a3 t, 0 <= a0 < 256 -> 0 <= a1 < 256 -> 0 <= a2 < 256 -> 0 <= a3 < 256 -> 0 <= t < 4 ->
  byte (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3) t = (if t =? 0 then a0 else if t =? 1 then a1 else if t =? 2 then a2 else a3).
Proof.
  intros a0 a1 a2 a3 t H0 H1 H2 H3 Ht. unfold byte.
  replace (a0 + 256 * a1 + 65536 * a2 + 16777216 * a3) with (a0 + 256 * (a1 + 256 * (a2 + 256 * a3))) by ring.
  assert (t = 0 \/ t = 1 \/ t = 2 \/ t = 3) as [-> | [-> | [-> | ->]]] by lia; cbn [Z.eqb Pos.eqb]; cbv iota.
  - rewrite Z.pow_0_r, Z.div_1_r. apply dg_mod. lia.
  - rewrite Z.pow_1_r. rewrite dg_div by lia. apply dg_mod. lia.
  - change (256 ^ 2) with (256 * 256). rewrite <- Z.div_div by lia. rewrite dg_div by lia. rewrite dg_div by lia. apply dg_mod. lia.
  - change (256 ^ 3) with (256 * 256 * 256). rewrite <- !Z.div_div by lia. rewrite dg_div by lia. rewrite dg_div by lia. rewrite dg_div by lia.
    apply Z.mod_small. lia.
Qed.

Lemma byte_pk4 : forall b0 b1 b2 b3 t, 0 <= t < 4 ->
  byte (pk4 b0 b1 b2 b3) t = (if t =? 0 then b0 else if t =? 1 then b1 else if t =? 2 then b2 else b3) mod 256.
Proof.
  intros b0 b1 b2 b3 t Ht. unfold pk4.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)) as H0. pose proof (Z.mod_pos_bound b1 256 ltac:(lia)) as H1.
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)) as H2. pose proof (Z.mod_pos_bound b3 256 ltac:(lia)) as H3.
  rewrite byte_digits by assumption. destruct (t =? 0); [reflexivity |]. destruct (t =? 1); [reflexivity |]. destruct (t =? 2); reflexivity.
Qed.

Lemma loadb_xb : forall IN off k, xt_bytes IN = 1 -> 0 <= k < 16 ->
  xb (x86_mm_loadu_si128_b IN off) k = Znth (off + k) IN 0.
Proof.
  intros IN off k Hb Hk. unfold x86_mm_loadu_si128_b, x86_word_b.
  pose proof (xt_bytes_Znth IN (off + k) Hb) as Hr.
  xb_case k; unfold xb; rewrite Znth_agen by (cbn; lia); rewrite byte_pk4 by (cbn; lia); cbn;
    rewrite (Z.mod_small (Znth _ IN 0) 256) by (apply (xt_bytes_Znth IN _ Hb)); f_equal; ring.
Qed.
