(* NEON model of the s8/u8 rmin/rmax/rminmax packages (shared intrinsic contract library, Coq side).
   int8x16_t / uint8x16_t are structs of 16 scalar lanes; int8x8_t / uint8x8_t are a 64-bit register
   (lane k = byte k, little endian).  lane8s / lane8u read a lane (signed / unsigned); pack8 is the
   Horner packing of the unsigned bytes (m0 is the least significant byte). *)
From Coq Require Import ZArith String List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Export Mem SeparationLogic.
From SimpleC.SL Require Import IntLib.
Import Snaive_C_Rules64.
Local Open Scope string_scope.
Local Open Scope sac.
Local Open Scope Z_scope.

Definition UndefStructPredint8x16_t (p:Z) : Assertion :=
 (&(p # "int8x16_t" ->ₛ "s0")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s1")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s2")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s3")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s4")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s5")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s6")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s7")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s8")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s9")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s10")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s11")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s12")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s13")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s14")) # Char |->_ **
 (&(p # "int8x16_t" ->ₛ "s15")) # Char |->_.

Definition UndefStructPreduint8x16_t (p:Z) : Assertion :=
 (&(p # "uint8x16_t" ->ₛ "s0")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s1")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s2")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s3")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s4")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s5")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s6")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s7")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s8")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s9")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s10")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s11")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s12")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s13")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s14")) # UChar |->_ **
 (&(p # "uint8x16_t" ->ₛ "s15")) # UChar |->_.

Definition pack8 (m0 m1 m2 m3 m4 m5 m6 m7 : Z) : Z :=
  unsigned_last_nbits m0 8 + 256 * (unsigned_last_nbits m1 8 + 256 * (unsigned_last_nbits m2 8 +
  256 * (unsigned_last_nbits m3 8 + 256 * (unsigned_last_nbits m4 8 + 256 * (unsigned_last_nbits m5 8 +
  256 * (unsigned_last_nbits m6 8 + 256 * unsigned_last_nbits m7 8)))))).
Definition lane8s (w k : Z) : Z := signed_last_nbits (Z.shiftr w (8 * k)) 8.
Definition lane8u (w k : Z) : Z := unsigned_last_nbits (Z.shiftr w (8 * k)) 8.

Ltac nfks := match goal with |- context[lane8s _ ?e] => let e' := eval vm_compute in e in progress change e with e' end.
Ltac nfku := match goal with |- context[lane8u _ ?e] => let e' := eval vm_compute in e in progress change e with e' end.

(* ---- s8 lanes ---- *)
Lemma lane8s_range : forall w k, -128 <= lane8s w k <= 127.
Proof.
  intros. unfold lane8s.
  pose proof (signed_Lastnbits_range (Z.shiftr w (8 * k)) 8 ltac:(lia)) as H.
  replace (2 ^ (8 - 1)) with 128 in H by reflexivity.
  lia.
Qed.

Lemma signed8_unsigned8 : forall m, -128 <= m <= 127 -> signed_last_nbits (unsigned_last_nbits m 8) 8 = m.
Proof.
  intros m H. unfold signed_last_nbits, unsigned_last_nbits.
  rewrite Z.mod_mod by (compute; lia).
  replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity.
  destruct (Z_lt_ge_dec m 0) as [Hn|Hn].
  - assert (E : m mod 256 = m + 256) by (replace m with ((m + 256) + (-1) * 256) at 1 by lia; rewrite Z.mod_add by lia; apply Z.mod_small; lia).
    rewrite E. destruct (compcert.lib.Coqlib.zlt (m + 256) 128); lia.
  - rewrite Z.mod_small by lia. destruct (compcert.lib.Coqlib.zlt m 128); lia.
Qed.

Lemma lane8s_cons0 : forall u R, 0 <= u < 256 -> lane8s (u + 256 * R) 0 = signed_last_nbits u 8.
Proof.
  intros u R H. unfold lane8s. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r.
  unfold signed_last_nbits. replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lane8s_consS : forall u R k, 0 <= u < 256 -> 1 <= k -> lane8s (u + 256 * R) k = lane8s R (k - 1).
Proof.
  intros u R k H Hk. unfold lane8s.
  replace (8 * k) with (8 + 8 * (k - 1)) by lia.
  rewrite <- (Z.shiftr_shiftr (u + 256 * R) 8 (8 * (k - 1))) by lia.
  f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.div_add by lia.
  rewrite (Z.div_small u 256) by lia. lia.
Qed.

Lemma lane8s_last : forall m, -128 <= m <= 127 -> lane8s (unsigned_last_nbits m 8) 0 = m.
Proof.
  intros m H. unfold lane8s. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r. apply signed8_unsigned8. exact H.
Qed.

Lemma lane8s_pack8 : forall m0 m1 m2 m3 m4 m5 m6 m7,
  -128 <= m0 <= 127 -> -128 <= m1 <= 127 -> -128 <= m2 <= 127 -> -128 <= m3 <= 127 ->
  -128 <= m4 <= 127 -> -128 <= m5 <= 127 -> -128 <= m6 <= 127 -> -128 <= m7 <= 127 ->
  lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 0 = m0 /\ lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 1 = m1 /\
  lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 2 = m2 /\ lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 3 = m3 /\
  lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 4 = m4 /\ lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 5 = m5 /\
  lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 6 = m6 /\ lane8s (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 7 = m7.
Proof.
  intros m0 m1 m2 m3 m4 m5 m6 m7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold pack8.
  assert (U : forall m, 0 <= unsigned_last_nbits m 8 < 256).
  { intros m. pose proof (unsigned_Lastnbits_range m 8 ltac:(lia)) as H. replace (2 ^ 8) with 256 in H by reflexivity. exact H. }
  pose proof (U m0) as U0. pose proof (U m1) as U1. pose proof (U m2) as U2. pose proof (U m3) as U3.
  pose proof (U m4) as U4. pose proof (U m5) as U5. pose proof (U m6) as U6.
  repeat split.
  - rewrite lane8s_cons0 by exact U0. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U1; try exact U0; lia). try nfks. rewrite lane8s_cons0 by exact U1. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). try nfks.
    rewrite lane8s_cons0 by exact U2. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). rewrite lane8s_consS by (try exact U2; lia). try nfks.
    rewrite lane8s_cons0 by exact U3. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). rewrite lane8s_consS by (try exact U2; lia).
    rewrite lane8s_consS by (try exact U3; lia). try nfks.
    rewrite lane8s_cons0 by exact U4. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). rewrite lane8s_consS by (try exact U2; lia).
    rewrite lane8s_consS by (try exact U3; lia). rewrite lane8s_consS by (try exact U4; lia). try nfks.
    rewrite lane8s_cons0 by exact U5. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). rewrite lane8s_consS by (try exact U2; lia).
    rewrite lane8s_consS by (try exact U3; lia). rewrite lane8s_consS by (try exact U4; lia). rewrite lane8s_consS by (try exact U5; lia). try nfks.
    rewrite lane8s_cons0 by exact U6. apply signed8_unsigned8. lia.
  - rewrite lane8s_consS by (try exact U0; lia). rewrite lane8s_consS by (try exact U1; lia). rewrite lane8s_consS by (try exact U2; lia).
    rewrite lane8s_consS by (try exact U3; lia). rewrite lane8s_consS by (try exact U4; lia). rewrite lane8s_consS by (try exact U5; lia).
    rewrite lane8s_consS by (try exact U6; lia). try nfks.
    apply lane8s_last. lia.
Qed.

(* ---- s8 element ranges from the byte array ---- *)
Definition s8_list (A : list Z) (n : Z) : Prop :=
  forall i, 0 <= i < n -> -128 <= Znth i A 0 <= 127.

Lemma full_elem_range_core_s8 : forall x n l i, 0 <= i < n ->
  CharArray.full x n l |-- “ -128 <= Znth i l 0 <= 127 ”.
Proof.
  intros.
  sep_apply (CharArray.full_split_to_missing_i x i n l 0); [| lia].
  prop_apply store_char_range. Intros.
  change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *.
  entailer!.
Qed.

Lemma full_elem_range_s8 : forall x n l i, 0 <= i < n ->
  CharArray.full x n l |-- “ -128 <= Znth i l 0 <= 127 ” && CharArray.full x n l.
Proof.
  intros.
  prop_apply (full_elem_range_core_s8 x n l i H). Intros.
  entailer!.
Qed.

Lemma full_all_range_s8 : forall x n l,
  CharArray.full x n l |-- “ s8_list l n ”.
Proof.
  intros.
  unfold derivable1, coq_prop, s8_list.
  intros s Hs i Hi.
  exact (full_elem_range_core_s8 x n l i Hi s Hs).
Qed.

Lemma full_all_range_keep_s8 : forall x n l,
  CharArray.full x n l |-- “ s8_list l n ” && CharArray.full x n l.
Proof.
  intros.
  prop_apply (full_all_range_s8 x n l). Intros.
  entailer!.
Qed.

(* ---- u8 lanes ---- *)
Lemma lane8u_range : forall w k, 0 <= lane8u w k <= 255.
Proof.
  intros. unfold lane8u.
  pose proof (unsigned_Lastnbits_range (Z.shiftr w (8 * k)) 8 ltac:(lia)) as H.
  replace (2 ^ 8) with 256 in H by reflexivity.
  lia.
Qed.

Lemma unsigned8_unsigned8 : forall m, 0 <= m <= 255 -> unsigned_last_nbits (unsigned_last_nbits m 8) 8 = m.
Proof.
  intros m H. unfold unsigned_last_nbits.
  rewrite Z.mod_mod by (compute; lia).
  replace (2 ^ 8) with 256 by reflexivity.
  apply Z.mod_small. lia.
Qed.

Lemma lane8u_cons0 : forall u R, 0 <= u < 256 -> lane8u (u + 256 * R) 0 = unsigned_last_nbits u 8.
Proof.
  intros u R H. unfold lane8u. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r.
  unfold unsigned_last_nbits. replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lane8u_consS : forall u R k, 0 <= u < 256 -> 1 <= k -> lane8u (u + 256 * R) k = lane8u R (k - 1).
Proof.
  intros u R k H Hk. unfold lane8u.
  replace (8 * k) with (8 + 8 * (k - 1)) by lia.
  rewrite <- (Z.shiftr_shiftr (u + 256 * R) 8 (8 * (k - 1))) by lia.
  f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.div_add by lia.
  rewrite (Z.div_small u 256) by lia. lia.
Qed.

Lemma lane8u_last : forall m, 0 <= m <= 255 -> lane8u (unsigned_last_nbits m 8) 0 = m.
Proof.
  intros m H. unfold lane8u. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r. apply unsigned8_unsigned8. exact H.
Qed.

Lemma lane8u_pack8 : forall m0 m1 m2 m3 m4 m5 m6 m7,
  0 <= m0 <= 255 -> 0 <= m1 <= 255 -> 0 <= m2 <= 255 -> 0 <= m3 <= 255 ->
  0 <= m4 <= 255 -> 0 <= m5 <= 255 -> 0 <= m6 <= 255 -> 0 <= m7 <= 255 ->
  lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 0 = m0 /\ lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 1 = m1 /\
  lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 2 = m2 /\ lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 3 = m3 /\
  lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 4 = m4 /\ lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 5 = m5 /\
  lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 6 = m6 /\ lane8u (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 7 = m7.
Proof.
  intros m0 m1 m2 m3 m4 m5 m6 m7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold pack8.
  assert (U : forall m, 0 <= unsigned_last_nbits m 8 < 256).
  { intros m. pose proof (unsigned_Lastnbits_range m 8 ltac:(lia)) as H. replace (2 ^ 8) with 256 in H by reflexivity. exact H. }
  pose proof (U m0) as U0. pose proof (U m1) as U1. pose proof (U m2) as U2. pose proof (U m3) as U3.
  pose proof (U m4) as U4. pose proof (U m5) as U5. pose proof (U m6) as U6.
  repeat split.
  - rewrite lane8u_cons0 by exact U0. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U1; try exact U0; lia). try nfku. rewrite lane8u_cons0 by exact U1. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). try nfku.
    rewrite lane8u_cons0 by exact U2. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). rewrite lane8u_consS by (try exact U2; lia). try nfku.
    rewrite lane8u_cons0 by exact U3. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). rewrite lane8u_consS by (try exact U2; lia).
    rewrite lane8u_consS by (try exact U3; lia). try nfku.
    rewrite lane8u_cons0 by exact U4. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). rewrite lane8u_consS by (try exact U2; lia).
    rewrite lane8u_consS by (try exact U3; lia). rewrite lane8u_consS by (try exact U4; lia). try nfku.
    rewrite lane8u_cons0 by exact U5. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). rewrite lane8u_consS by (try exact U2; lia).
    rewrite lane8u_consS by (try exact U3; lia). rewrite lane8u_consS by (try exact U4; lia). rewrite lane8u_consS by (try exact U5; lia). try nfku.
    rewrite lane8u_cons0 by exact U6. apply unsigned8_unsigned8. lia.
  - rewrite lane8u_consS by (try exact U0; lia). rewrite lane8u_consS by (try exact U1; lia). rewrite lane8u_consS by (try exact U2; lia).
    rewrite lane8u_consS by (try exact U3; lia). rewrite lane8u_consS by (try exact U4; lia). rewrite lane8u_consS by (try exact U5; lia).
    rewrite lane8u_consS by (try exact U6; lia). try nfku.
    apply lane8u_last. lia.
Qed.

(* ---- u8 element ranges from the byte array ---- *)
Definition u8_list (A : list Z) (n : Z) : Prop :=
  forall i, 0 <= i < n -> 0 <= Znth i A 0 <= 255.

Lemma full_elem_range_core_u8 : forall x n l i, 0 <= i < n ->
  UCharArray.full x n l |-- “ 0 <= Znth i l 0 <= 255 ”.
Proof.
  intros.
  sep_apply (UCharArray.full_split_to_missing_i x i n l 0); [| lia].
  prop_apply store_uchar_range. Intros.
  change Byte.max_unsigned with 255 in *.
  entailer!.
Qed.

Lemma full_elem_range_u8 : forall x n l i, 0 <= i < n ->
  UCharArray.full x n l |-- “ 0 <= Znth i l 0 <= 255 ” && UCharArray.full x n l.
Proof.
  intros.
  prop_apply (full_elem_range_core_u8 x n l i H). Intros.
  entailer!.
Qed.

Lemma full_all_range_u8 : forall x n l,
  UCharArray.full x n l |-- “ u8_list l n ”.
Proof.
  intros.
  unfold derivable1, coq_prop, u8_list.
  intros s Hs i Hi.
  exact (full_elem_range_core_u8 x n l i Hi s Hs).
Qed.

Lemma full_all_range_keep_u8 : forall x n l,
  UCharArray.full x n l |-- “ u8_list l n ” && UCharArray.full x n l.
Proof.
  intros.
  prop_apply (full_all_range_u8 x n l). Intros.
  entailer!.
Qed.

