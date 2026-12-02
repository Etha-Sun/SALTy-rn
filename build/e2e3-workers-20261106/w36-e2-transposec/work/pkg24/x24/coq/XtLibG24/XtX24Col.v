(* The flag xt_colok3, its transformations (shifts of the register), the network xn24 and the bytes written by the stores of the x24 kernel. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col XtX86Col2 XtX86Col3 XtX86Col4.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From XtLibG24 Require Import XtX24Defs XtX24Net.
Import ListNotations.
Local Open Scope Z_scope.

Lemma colok3_elim_lok : forall IN is jc irow off len R, xt_colok3 IN is jc irow off len R = 1 -> xt_lokb R = true.
Proof. intros. unfold xt_colok3 in H. destruct (xt_lokb R); [reflexivity | discriminate]. Qed.

Lemma colok3_elim_bytes : forall IN is jc irow off len R, 0 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  forall m, 0 <= m < len -> xb R m = xt_sx IN is jc irow (off + m).
Proof.
  intros IN is jc irow off len R Hl H m Hm. unfold xt_colok3 in H.
  destruct (xt_lokb R); [| discriminate].
  destruct (list_eq_dec Z.eq_dec (sublist 0 len (x86_store_bytes_u R 16)) (xt_cols IN is jc irow off len)) as [E | E]; [| discriminate].
  assert (Hm' := f_equal (fun l => Znth m l 0) E). cbn beta in Hm'.
  rewrite Znth_sublist in Hm' by lia.
  rewrite Z.add_0_r in Hm'. rewrite x86_store_bytes_u_Znth in Hm' by lia.
  unfold xt_cols in Hm'. rewrite Znth_xt_gen in Hm' by lia. exact Hm'.
Qed.

Lemma colok3_intro : forall IN is jc irow off len R, 0 <= len <= 16 -> xt_lokb R = true ->
  (forall m, 0 <= m < len -> xb R m = xt_sx IN is jc irow (off + m)) -> xt_colok3 IN is jc irow off len R = 1.
Proof.
  intros IN is jc irow off len R Hl Hlok H. unfold xt_colok3. rewrite Hlok.
  assert (HL1 : Zlength (sublist 0 len (x86_store_bytes_u R 16)) = len).
  { rewrite Zlength_sublist by (rewrite Zlength_x86_store_bytes_u; lia). lia. }
  assert (HL2 : Zlength (xt_cols IN is jc irow off len) = len) by (unfold xt_cols; apply Zlength_xt_gen; lia).
  destruct (list_eq_dec Z.eq_dec (sublist 0 len (x86_store_bytes_u R 16)) (xt_cols IN is jc irow off len)) as [E | E]; [reflexivity |].
  exfalso. apply E. apply xt_gen_ext; [lia |].
  intros k Hk. rewrite HL1 in Hk. rewrite Znth_sublist by lia.
  rewrite Z.add_0_r. rewrite x86_store_bytes_u_Znth by lia.
  unfold xt_cols. rewrite Znth_xt_gen by lia. apply H. lia.
Qed.

Lemma colok3_weak : forall IN is jc irow off len len' R, 0 <= len' <= len -> len <= 16 -> xt_colok3 IN is jc irow off len R = 1 -> xt_colok3 IN is jc irow off len' R = 1.
Proof.
  intros. apply colok3_intro; [lia | exact (colok3_elim_lok _ _ _ _ _ _ _ H1) |].
  intros m Hm. apply (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H1). lia.
Qed.

(* the register after _mm_unpackhi_epi64(R, R): bytes 8.. move to the front *)
Lemma colok3_hi : forall IN is jc irow off len R, 8 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_colok3 IN is jc irow (off + 8) (len - 8) (x86_mm_unpackhi_epi64 R R) = 1.
Proof.
  intros IN is jc irow off len R Hl H.
  pose proof (colok3_elim_lok _ _ _ _ _ _ _ H) as Hlk.
  apply colok3_intro; [lia | apply lokb_hi64; exact Hlk; exact Hlk |].
  intros m Hm. rewrite unpackhi_epi64_xb by lia.
  assert (Hlt : (m <? 8) = true) by (apply Z.ltb_lt; lia). rewrite Hlt.
  rewrite (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H (m + 8) ltac:(lia)).
  f_equal. lia.
Qed.

Lemma colok3_bsr : forall IN is jc irow off len R k, 0 <= k < 16 -> k <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_colok3 IN is jc irow (off + k) (len - k) (x86_mm_bsrli_si128 R k) = 1.
Proof.
  intros IN is jc irow off len R k Hk Hl H.
  pose proof (colok3_elim_lok _ _ _ _ _ _ _ H) as Hlk.
  apply colok3_intro; [lia | unfold x86_mm_bsrli_si128; lok_tac |].
  intros m Hm. rewrite bsrli_xb by lia.
  assert (Hlt : (m + k <? 16) = true) by (apply Z.ltb_lt; lia). rewrite Hlt.
  rewrite (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H (m + k) ltac:(lia)).
  f_equal. lia.
Qed.

(* a row shift of whole elements: bytes 3k.. of the stream are the stream of the rows irow + k.. *)
Lemma xt_sx_rebase : forall IN is jc irow k t, xt_sx IN is jc irow (3 * k + t) = xt_sx IN is jc (irow + k) t.
Proof.
  intros. unfold xt_sx.
  assert (E1 : (3 * k + t) / 3 = k + t / 3) by (replace (3 * k + t) with (k * 3 + t) by lia; rewrite Z.div_add_l by lia; lia).
  assert (E2 : (3 * k + t) mod 3 = t mod 3) by (replace (3 * k + t) with (t + k * 3) by lia; rewrite Z.mod_add by lia; reflexivity).
  rewrite E1, E2. f_equal. ring.
Qed.

Lemma colok3_rebase : forall IN is jc irow k off len R, xt_colok3 IN is jc irow (3 * k + off) len R = 1 -> 0 <= len <= 16 ->
  xt_colok3 IN is jc (irow + k) off len R = 1.
Proof.
  intros IN is jc irow k off len R H Hl.
  apply colok3_intro; [lia | exact (colok3_elim_lok _ _ _ _ _ _ _ H) |].
  intros m Hm. rewrite <- xt_sx_rebase. replace (3 * k + (off + m)) with ((3 * k + off) + m) by lia.
  exact (colok3_elim_bytes IN is jc irow (3 * k + off) len R Hl H m Hm).
Qed.

(* ---------------- lanes in range ---------------- *)
Lemma lor_lt32 : forall a b, 0 <= a < 4294967296 -> 0 <= b < 4294967296 -> 0 <= Z.lor a b < 4294967296.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia |].
  assert (Hm : forall x, 0 <= x < 4294967296 -> Z.land x (Z.ones 32) = x).
  { intros x Hx. rewrite Z.land_ones by lia. change (2 ^ 32) with 4294967296. apply Z.mod_small. lia. }
  rewrite <- (Hm a Ha) at 1. rewrite <- (Hm b Hb) at 1. rewrite <- Z.land_lor_distr_l. rewrite Z.land_ones by lia.
  change (2 ^ 32) with 4294967296. apply Z.mod_pos_bound. lia.
Qed.

Lemma lokb_or : forall X Y, xt_lokb X = true -> xt_lokb Y = true -> xt_lokb (x86_mm_or_si128 X Y) = true.
Proof.
  intros X Y HX HY. unfold x86_mm_or_si128, lw2. apply lokb_intro; [apply Zlength_agen; lia |].
  intros j Hj. rewrite Znth_agen by lia. unfold l_or. apply lor_lt32; [apply (lokb_nth X j HX); lia | apply (lokb_nth Y j HY); lia].
Qed.

Lemma lokb_lo8 : forall X Y, xt_lokb (x86_mm_unpacklo_epi8 X Y) = true. Proof. intros. unfold x86_mm_unpacklo_epi8. lok_tac. Qed.
Lemma lokb_hi8 : forall X Y, xt_lokb (x86_mm_unpackhi_epi8 X Y) = true. Proof. intros. unfold x86_mm_unpackhi_epi8. lok_tac. Qed.
Lemma lokb_shuf : forall X Y, xt_lokb (x86_mm_shuffle_epi8 X Y) = true. Proof. intros. unfold x86_mm_shuffle_epi8. lok_tac. Qed.

(* ---------------- the network ---------------- *)
Definition xn24 (X0 X1 X2 X3 : list Z) (c : Z) : list Z :=
  let v10 := x86_mm_unpacklo_epi8 X0 X1 in let v11 := x86_mm_unpackhi_epi8 X0 X1 in
  let v12 := x86_mm_unpacklo_epi8 X2 X3 in let v13 := x86_mm_unpackhi_epi8 X2 X3 in
  let v30 := x86_mm_unpacklo_epi8 v10 v12 in let v31 := x86_mm_unpackhi_epi8 v10 v12 in let v32 := x86_mm_unpacklo_epi8 v11 v13 in
  if c =? 0 then x86_mm_shuffle_epi8 v30 (x86_mm_loadu_si128_b xt_pos0 0)
  else if c =? 1 then x86_mm_or_si128 (x86_mm_shuffle_epi8 v30 (x86_mm_loadu_si128_b xt_pos2 0)) (x86_mm_shuffle_epi8 v31 (x86_mm_loadu_si128_b xt_pos3 0))
  else if c =? 2 then x86_mm_or_si128 (x86_mm_shuffle_epi8 v31 (x86_mm_loadu_si128_b xt_pos4 0)) (x86_mm_shuffle_epi8 v32 (x86_mm_loadu_si128_b xt_pos5 0))
  else x86_mm_shuffle_epi8 v32 (x86_mm_loadu_si128_b xt_pos1 0).

Lemma lokb_xn24 : forall X0 X1 X2 X3 c, xt_lokb (xn24 X0 X1 X2 X3 c) = true.
Proof.
  intros. unfold xn24. cbv zeta.
  destruct (c =? 0); [apply lokb_shuf |].
  destruct (c =? 1); [apply lokb_or; apply lokb_shuf |].
  destruct (c =? 2); [apply lokb_or; apply lokb_shuf | apply lokb_shuf].
Qed.

Lemma loadb_xb_mod : forall T off k, 0 <= k < 16 -> xb (x86_mm_loadu_si128_b T off) k = Znth (off + k) T 0 mod 256.
Proof.
  intros T off k Hk. unfold x86_mm_loadu_si128_b, x86_word_b.
  xb_case k; unfold xb; rewrite Znth_agen by (cbn; lia); rewrite byte_pk4 by (cbn; lia); cbn; f_equal; f_equal; ring.
Qed.

Definition xsel (X0 X1 X2 X3 : list Z) (r : Z) : list Z := if r =? 0 then X0 else if r =? 1 then X1 else if r =? 2 then X2 else X3.

Ltac tabv := repeat match goal with
  | |- context [Znth ?i ?T 0 mod 256] =>
      first [ constr_eq T xt_pos0 | constr_eq T xt_pos1 | constr_eq T xt_pos2 | constr_eq T xt_pos3 | constr_eq T xt_pos4 | constr_eq T xt_pos5 ];
      let v := eval vm_compute in (Znth i T 0 mod 256) in change (Znth i T 0 mod 256) with v
  end.

Ltac xn_cbn := cbn -[xb Znth bsel byte agen x86_mm_unpacklo_epi8 x86_mm_unpackhi_epi8 x86_mm_shuffle_epi8 x86_mm_or_si128 x86_mm_loadu_si128_b xt_pos0 xt_pos1 xt_pos2 xt_pos3 xt_pos4 xt_pos5].

Ltac xn_rw :=
  repeat (first [ rewrite unpacklo_epi8_xb by (cbn; lia) | rewrite unpackhi_epi8_xb by (cbn; lia) | rewrite shuffle_epi8_xb by (cbn; lia)
                | rewrite or_si128_xb by (cbn; lia) | rewrite loadb_xb_mod by (cbn; lia) ]; tabv; xn_cbn).

Lemma xn24_xb : forall X0 X1 X2 X3 c m, 0 <= c < 4 -> 0 <= m < 12 -> xb (xn24 X0 X1 X2 X3 c) m = xb (xsel X0 X1 X2 X3 (m / 3)) (3 * c + m mod 3).
Proof.
  intros X0 X1 X2 X3 c m Hc Hm.
  assert (c = 0 \/ c = 1 \/ c = 2 \/ c = 3) as Hcc by lia.
  assert (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7 \/ m = 8 \/ m = 9 \/ m = 10 \/ m = 11) as Hmm by lia.
  destruct Hcc as [-> | [-> | [-> | ->]]];
  destruct Hmm as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]];
  unfold xn24; cbv zeta; xn_cbn;
  xn_rw; unfold xsel; xn_cbn; rewrite ?Z.lor_0_l, ?Z.lor_0_r; try reflexivity.
Qed.

Lemma colok3_net : forall IN IS g irow n c X0 X1 X2 X3, 0 <= n <= 4 -> 0 <= c < 4 ->
  (forall r, 0 <= r < n -> forall k, 0 <= k < 16 -> xb (xsel X0 X1 X2 X3 r) k = Znth ((irow + r) * IS + 12 * g + k) IN 0) ->
  xt_colok3 IN IS (4 * g + c) irow 0 (3 * n) (xn24 X0 X1 X2 X3 c) = 1.
Proof.
  intros IN IS g irow n c X0 X1 X2 X3 Hn Hc H.
  apply colok3_intro; [lia | apply lokb_xn24 |].
  intros m Hm. rewrite xn24_xb by lia.
  pose proof (Z.div_mod m 3 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound m 3 ltac:(lia)) as Hmb.
  assert (Hr : 0 <= m / 3 < n) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite (H (m / 3) Hr (3 * c + m mod 3) ltac:(lia)).
  unfold xt_sx. f_equal. rewrite Z.add_0_l. ring.
Qed.

(* ---------------- the bytes the stores write ---------------- *)
Lemma xt_store_l8 : forall IN is jc irow off len R, 8 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  x86_store_bytes_u R 8 = xt_cols IN is jc irow off 8.
Proof.
  intros IN is jc irow off len R Hl H. apply xt_gen_ext.
  - rewrite Zlength_x86_store_bytes_u by lia. unfold xt_cols. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_x86_store_bytes_u in Hm by lia. rewrite x86_store_bytes_u_Znth by lia.
    unfold xt_cols. rewrite Znth_xt_gen by lia. apply (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H); lia.
Qed.

Lemma xt_store_s4 : forall IN is jc irow off len R, 4 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_s4 R = xt_cols IN is jc irow off 4.
Proof.
  intros IN is jc irow off len R Hl H. pose proof (colok3_elim_lok _ _ _ _ _ _ _ H) as Hlk.
  pose proof (lokb_nth R 0 Hlk ltac:(lia)) as H0.
  unfold xt_s4, x86_mm_cvtsi128_si32. rewrite unsigned_last_nbits_s32 by exact H0.
  apply xt_gen_ext.
  - unfold le_bytes_u. rewrite Zlength_cagen by lia. unfold xt_cols. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia.
    unfold le_bytes_u. change (cagen 4 _) with (agen 4 (fun k => (Znth 0 R 0 / 256 ^ k) mod 256)). rewrite Znth_agen by lia.
    unfold xt_cols. rewrite Znth_xt_gen by lia.
    rewrite <- (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H m ltac:(lia)).
    unfold xb, X86Base.byte. assert (E : m / 4 = 0) by (apply Z.div_small; lia). assert (E2 : m mod 4 = m) by (apply Z.mod_small; lia).
    rewrite E, E2. reflexivity.
Qed.

Lemma xt_store_s2 : forall IN is jc irow off len R, 2 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_s2 R = xt_cols IN is jc irow off 2.
Proof.
  intros IN is jc irow off len R Hl H. pose proof (colok3_elim_lok _ _ _ _ _ _ _ H) as Hlk.
  pose proof (lokb_nth R 0 Hlk ltac:(lia)) as H0.
  unfold xt_s2, x86_mm_cvtsi128_si32. rewrite unsigned_last_nbits_s32_16 by exact H0.
  apply xt_gen_ext.
  - unfold le_bytes_u. rewrite Zlength_cagen by lia. unfold xt_cols. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. rewrite Zlength_le_bytes_u in Hm by lia.
    unfold le_bytes_u. change (cagen 2 _) with (agen 2 (fun k => (Znth 0 R 0 mod 65536 / 256 ^ k) mod 256)). rewrite Znth_agen by lia.
    unfold xt_cols. rewrite Znth_xt_gen by lia.
    rewrite <- (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H m ltac:(lia)).
    unfold xb, X86Base.byte. assert (E : m / 4 = 0) by (apply Z.div_small; lia). assert (E2 : m mod 4 = m) by (apply Z.mod_small; lia).
    rewrite E, E2.
    assert (m = 0 \/ m = 1) as [-> | ->] by lia.
    + rewrite !Z.pow_0_r, !Z.div_1_r. apply zA.
    + rewrite !Z.pow_1_r. apply zB.
Qed.

Lemma xt_store_e2 : forall IN is jc irow off len R i, 0 <= i < 8 -> 2 * i + 2 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_e2 R i = xt_cols IN is jc irow (off + 2 * i) 2.
Proof.
  intros IN is jc irow off len R i Hi Hl H.
  apply xt_gen_ext.
  - unfold xt_e2, le_bytes_u. rewrite Zlength_cagen by lia. unfold xt_cols. rewrite Zlength_xt_gen by lia. reflexivity.
  - intros m Hm. assert (Hl2 : Zlength (xt_e2 R i) = 2) by (unfold xt_e2; apply Zlength_le_bytes_u; lia). rewrite Hl2 in Hm.
    rewrite xt_e2_Znth by lia. unfold xt_cols. rewrite Znth_xt_gen by lia.
    rewrite (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H (2 * i + m) ltac:(lia)).
    f_equal. lia.
Qed.

Lemma xt_store_s1 : forall IN is jc irow off len R, 3 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_one (xt_s1 R) = xt_cols IN is jc irow (off + 2) 1.
Proof.
  intros IN is jc irow off len R Hl H.
  rewrite xt_s1_xb. unfold xt_one, xt_cols.
  assert (Hg : forall f, xt_gen 1 f = [f 0]) by (intros f; reflexivity). rewrite Hg.
  rewrite (colok3_elim_bytes IN is jc irow off len R ltac:(lia) H 2 ltac:(lia)).
  rewrite ?Z.add_0_r. reflexivity.
Qed.

Lemma xt_rd_land_4 : forall n, Z.land n (-4) = xt_rd n 4.
Proof. intros n. unfold xt_rd. exact (xt_land_neg_pow n 2 ltac:(lia)). Qed.

Lemma xt_store_e2_4 : forall IN is jc irow off len R, 6 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_e2 R 2 = xt_cols IN is jc irow (off + 4) 2.
Proof.
  intros IN is jc irow off len R Hl H. rewrite (xt_store_e2 IN is jc irow off len R 2 ltac:(lia) ltac:(lia) H). reflexivity.
Qed.

Lemma colok3_rebase_eq : forall IN is jc irow irow' k off len R, irow' = irow + k -> 0 <= len <= 16 ->
  xt_colok3 IN is jc irow (3 * k + off) len R = 1 -> xt_colok3 IN is jc irow' off len R = 1.
Proof. intros. subst. apply colok3_rebase; assumption. Qed.

Lemma xt_store_s1e : forall IN is jc irow off off2 len R, off2 = off + 2 -> 3 <= len <= 16 -> xt_colok3 IN is jc irow off len R = 1 ->
  xt_cols IN is jc irow off2 1 = [unsigned_last_nbits (x86_mm_cvtsi128_si32 (x86_mm_bsrli_si128 R 2)) 8].
Proof.
  intros IN is jc irow off off2 len R Ho Hl H. subst off2. symmetry.
  exact (xt_store_s1 IN is jc irow off len R Hl H).
Qed.
