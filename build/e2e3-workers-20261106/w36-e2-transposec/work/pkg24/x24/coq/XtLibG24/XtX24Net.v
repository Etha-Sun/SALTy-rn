(* Byte-level reasoning about the SSSE3 network of the x24 transpose kernel (unpack_epi8, shuffle_epi8, or, bsrli, extract_epi16).
   xb X m = byte m of the 128-bit register with lanes X (X86Lib byte model).  The network xn24 is the C code of the kernel register by register. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col XtX86Col2.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From XtLibG24 Require Import XtX24Defs.
Import ListNotations.
Local Open Scope Z_scope.

Lemma xb_range : forall X m, 0 <= xb X m < 256.
Proof. intros. unfold xb, byte. apply Z.mod_pos_bound. lia. Qed.

Lemma xb_bsel : forall X m, bsel X m = xb X m.
Proof. reflexivity. Qed.

(* a register built from four bytes per lane *)
Lemma xb_pk4gen : forall (h : Z -> Z -> Z) m, 0 <= m < 16 ->
  xb (agen 4 (fun j => pk4 (h j 0) (h j 1) (h j 2) (h j 3))) m = h (m / 4) (m mod 4) mod 256.
Proof.
  intros h m Hm. unfold xb.
  assert (Hj : 0 <= m / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite Znth_agen by lia. rewrite byte_pk4 by (apply Z.mod_pos_bound; lia).
  pose proof (Z.mod_pos_bound m 4 ltac:(lia)) as Ht.
  assert (m mod 4 = 0 \/ m mod 4 = 1 \/ m mod 4 = 2 \/ m mod 4 = 3) as [E | [E | [E | E]]] by lia; rewrite E; cbn [Z.eqb Pos.eqb]; cbv iota; reflexivity.
Qed.

Lemma xb_pk4f : forall (f : Z -> Z) m, 0 <= m < 16 ->
  xb (agen 4 (fun j => pk4 (f (4 * j)) (f (4 * j + 1)) (f (4 * j + 2)) (f (4 * j + 3)))) m = f m mod 256.
Proof.
  intros f m Hm. unfold xb.
  assert (Hj : 0 <= m / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite Znth_agen by lia. rewrite byte_pk4 by (apply Z.mod_pos_bound; lia).
  pose proof (Z.div_mod m 4 ltac:(lia)) as Hdm. pose proof (Z.mod_pos_bound m 4 ltac:(lia)) as Ht.
  assert (m mod 4 = 0 \/ m mod 4 = 1 \/ m mod 4 = 2 \/ m mod 4 = 3) as [E | [E | [E | E]]] by lia; rewrite E; cbn [Z.eqb Pos.eqb]; cbv iota; f_equal; f_equal; lia.
Qed.

Lemma mod256_id : forall x, 0 <= x < 256 -> x mod 256 = x.
Proof. intros. apply Z.mod_small. lia. Qed.

(* ---------------- unpack_epi8 ---------------- *)
Lemma unpacklo_epi8_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpacklo_epi8 X Y) m = xb (if m mod 2 =? 0 then X else Y) (m / 2).
Proof.
  intros X Y m Hm. unfold x86_mm_unpacklo_epi8.
  rewrite (xb_pk4f (fun t => bsel (if t mod 2 =? 0 then X else Y) (t / 2 + 0)) m Hm). cbv beta.
  rewrite Z.add_0_r, xb_bsel. apply mod256_id. apply xb_range.
Qed.

Lemma unpackhi_epi8_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpackhi_epi8 X Y) m = xb (if m mod 2 =? 0 then X else Y) (m / 2 + 8).
Proof.
  intros X Y m Hm. unfold x86_mm_unpackhi_epi8.
  rewrite (xb_pk4f (fun t => bsel (if t mod 2 =? 0 then X else Y) (t / 2 + 8)) m Hm). cbv beta.
  rewrite xb_bsel. apply mod256_id. apply xb_range.
Qed.

(* ---------------- shuffle_epi8 ---------------- *)
Lemma shuffle_epi8_xb : forall X P m, 0 <= m < 16 ->
  xb (x86_mm_shuffle_epi8 X P) m = (if 128 <=? xb P m then 0 else xb X (xb P m mod 16)).
Proof.
  intros X P m Hm. unfold x86_mm_shuffle_epi8.
  refine (eq_trans (xb_pk4gen (fun j t => let g := j / 4 in
      let c := byte (Znth j P 0) t in if 128 <=? c then 0 else byte (Znth (4 * g + (c mod 16) / 4) X 0) ((c mod 16) mod 4)) m Hm) _). cbv beta.
  assert (Hj : 0 <= m / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (Hg : m / 4 / 4 = 0) by (apply Z.div_small; lia). cbv zeta. rewrite Hg, Z.mul_0_r, Z.add_0_l.
  fold (xb P m).
  destruct (128 <=? xb P m) eqn:E.
  - reflexivity.
  - pose proof (xb_range P m) as HP. apply Z.leb_gt in E.
    assert (Hc : 0 <= xb P m mod 16 < 16) by (apply Z.mod_pos_bound; lia).
    unfold xb at 2. fold (xb X (xb P m mod 16)).
    assert (Hq : (xb P m mod 16) / 4 = Z.div (xb P m mod 16) 4) by reflexivity.
    apply mod256_id. apply xb_range.
Qed.

(* ---------------- or ---------------- *)
Lemma byte_lor : forall a b t, 0 <= t -> byte (Z.lor a b) t = Z.lor (byte a t) (byte b t).
Proof.
  intros a b t Ht. unfold byte.
  assert (E : forall x, (x / 256 ^ t) mod 256 = Z.land (Z.shiftr x (8 * t)) 255).
  { intros x. replace (256 ^ t) with (2 ^ (8 * t)) by (replace 256 with (2 ^ 8) by reflexivity; rewrite <- Z.pow_mul_r by lia; reflexivity).
    rewrite <- Z.shiftr_div_pow2 by lia.
    replace 256 with (2 ^ 8) by reflexivity. rewrite <- (Z.land_ones _ 8) by lia. replace (Z.ones 8) with 255 by reflexivity. reflexivity. }
  rewrite !E. rewrite Z.shiftr_lor. rewrite Z.land_lor_distr_l. reflexivity.
Qed.

Lemma or_si128_xb : forall X Y m, 0 <= m < 16 -> xb (x86_mm_or_si128 X Y) m = Z.lor (xb X m) (xb Y m).
Proof.
  intros X Y m Hm. unfold xb, x86_mm_or_si128, lw2.
  assert (Hj : 0 <= m / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  rewrite Znth_agen by lia. unfold l_or. apply byte_lor. apply Z.mod_pos_bound. lia.
Qed.

(* ---------------- bsrli ---------------- *)
Lemma bsrli_xb : forall X I m, 0 <= m < 16 ->
  xb (x86_mm_bsrli_si128 X I) m = (if m + I <? 16 then xb X (m + I) else 0).
Proof.
  intros X I m Hm. unfold x86_mm_bsrli_si128.
  rewrite (xb_pk4f (fun t => if t + I <? 16 then bsel X (t + I) else 0) m Hm). cbv beta.
  destruct (m + I <? 16); [rewrite xb_bsel; apply mod256_id; apply xb_range | reflexivity].
Qed.

(* ---------------- extract_epi16 and the single-byte value ---------------- *)
Lemma ul16 : forall v, 0 <= v < 65536 -> unsigned_last_nbits v 16 = v.
Proof. intros v H. unfold unsigned_last_nbits. change (2 ^ 16) with 65536. apply Z.mod_small. lia. Qed.

Lemma xt_e2_Znth : forall R i m, 0 <= i < 8 -> 0 <= m < 2 -> Znth m (xt_e2 R i) 0 = xb R (2 * i + m).
Proof.
  intros R i m Hi Hm. unfold xt_e2, x86_mm_extract_epi16.
  assert (Hi8 : i mod 8 = i) by (apply Z.mod_small; lia). rewrite Hi8 in *.
  pose proof (Z.mod_pos_bound i 2 ltac:(lia)) as Hi2.
  set (v := half (Znth (i / 2) R 0) (i mod 2)).
  assert (Hv : 0 <= v < 65536) by (subst v; unfold half; apply Z.mod_pos_bound; lia).
  rewrite ul16 by exact Hv.
  unfold le_bytes_u. change (cagen 2 _) with (agen 2 (fun k => (v / 256 ^ k) mod 256)). rewrite Znth_agen by lia.
  assert (E1 : (v / 256 ^ m) mod 256 = byte v m) by reflexivity. rewrite E1. subst v. rewrite byte_half by lia.
  unfold xb.
  pose proof (Z.div_mod i 2 ltac:(lia)) as Hdm.
  assert (E2 : (2 * i + m) / 4 = i / 2).
  { replace (2 * i + m) with ((i / 2) * 4 + (2 * (i mod 2) + m)) by lia. rewrite Z.div_add_l by lia. rewrite (Z.div_small (2 * (i mod 2) + m) 4) by lia. lia. }
  assert (E3 : (2 * i + m) mod 4 = 2 * (i mod 2) + m).
  { pose proof (Z.div_mod i 2 ltac:(lia)). pose proof (Z.mod_pos_bound i 2 ltac:(lia)).
    replace (2 * i + m) with ((2 * (i mod 2) + m) + (i / 2) * 4) by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
  rewrite E2, E3. reflexivity.
Qed.

Lemma unsigned_last_nbits_s32_8 : forall x, 0 <= x < 4294967296 -> unsigned_last_nbits (s32 x) 8 = x mod 256.
Proof.
  intros x Hx. unfold unsigned_last_nbits, s32. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec x 2147483648).
  - reflexivity.
  - replace (x - M32) with (x + (-16777216) * 256) by (unfold M32; lia). rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma xt_s1_xb : forall R, xt_s1 R = xb R 2.
Proof.
  intros R. unfold xt_s1, x86_mm_cvtsi128_si32.
  assert (H0 : 0 <= Znth 0 (x86_mm_bsrli_si128 R 2) 0 < 4294967296).
  { unfold x86_mm_bsrli_si128. rewrite Znth_agen by lia. apply pk4_range. }
  rewrite unsigned_last_nbits_s32_8 by exact H0.
  pose proof (bsrli_xb R 2 0 ltac:(lia)) as HB. cbn in HB.
  unfold xb in HB at 1. unfold byte in HB. rewrite Z.pow_0_r, Z.div_1_r in HB. cbn in HB. exact HB.
Qed.
