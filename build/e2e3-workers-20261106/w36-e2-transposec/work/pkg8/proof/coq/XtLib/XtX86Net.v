(* Byte-level reasoning about the SSE2 unpack networks of the x16 transpose (x86 library X86Lib, byte memory model).
   xb X m = byte m of the 128-bit register with lanes X (the byte that _mm_storeu_si128 writes at offset m).
   NB: in this Coq environment lia / nia do not reason about / and mod; the lemmas below use the stdlib div/mod lemmas. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86.
From X86Lib Require Import X86Base X86Lib.
Import ListNotations.
Local Open Scope Z_scope.

Definition xb (X : list Z) (m : Z) : Z := byte (Znth (m / 4) X 0) (m mod 4).

Lemma x86_store_bytes_u_Znth : forall V n m, 0 <= m < n -> Znth m (x86_store_bytes_u V n) 0 = xb V m.
Proof. intros. unfold x86_store_bytes_u, xb. rewrite Znth_agen by lia. reflexivity. Qed.

Lemma Zlength_x86_store_bytes_u : forall V n, 0 <= n -> Zlength (x86_store_bytes_u V n) = n.
Proof. intros. unfold x86_store_bytes_u. apply Zlength_agen. lia. Qed.

(* ---------------- arithmetic: bytes of halves of words ---------------- *)
Lemma zA : forall y, (y mod 65536) mod 256 = y mod 256.
Proof. intros. symmetry. apply (Znumtheory.Zmod_div_mod 256 65536 y); [lia | lia | exists 256; reflexivity]. Qed.

Lemma zB : forall y, ((y mod 65536) / 256) mod 256 = (y / 256) mod 256.
Proof.
  intros y.
  assert (H : y mod (256 * 256) = y mod 256 + 256 * ((y / 256) mod 256)) by (apply Z.rem_mul_r; lia).
  change (256 * 256) with 65536 in H.
  pose proof (Z.mod_pos_bound y 256 ltac:(lia)) as H1.
  pose proof (Z.mod_pos_bound (y / 256) 256 ltac:(lia)) as H2.
  rewrite H.
  replace (y mod 256 + 256 * ((y / 256) mod 256)) with (((y / 256) mod 256) * 256 + y mod 256) by ring.
  rewrite Z.div_add_l by lia. rewrite (Z.div_small (y mod 256) 256) by lia.
  rewrite Z.add_0_r. apply Z.mod_small. lia.
Qed.

Lemma byte_half : forall x k b, 0 <= k <= 1 -> 0 <= b <= 1 -> byte (half x k) b = byte x (2 * k + b).
Proof.
  intros x k b Hk Hb. unfold byte, half.
  assert (k = 0 \/ k = 1) as [-> | ->] by lia; assert (b = 0 \/ b = 1) as [-> | ->] by lia; cbn; rewrite ?Z.div_1_r.
  - apply zA.
  - exact (zB x).
  - exact (zA (x / 65536)).
  - rewrite (zB (x / 65536)). rewrite Z.div_div by lia. reflexivity.
Qed.

Lemma byte_pk2_0 : forall A B, 0 <= A < 65536 -> byte (pk2 A B) 0 = byte A 0.
Proof.
  intros A B H. unfold pk2, byte. rewrite !Z.pow_0_r, !Z.div_1_r. rewrite (Z.mod_small A 65536) by lia.
  replace (A + 65536 * (B mod 65536)) with (A + (256 * (B mod 65536)) * 256) by ring.
  rewrite (Z.mod_add A (256 * (B mod 65536)) 256) by lia. reflexivity.
Qed.

Lemma byte_pk2_1 : forall A B, 0 <= A < 65536 -> byte (pk2 A B) 1 = byte A 1.
Proof.
  intros A B H. unfold pk2, byte. rewrite !Z.pow_1_r. rewrite (Z.mod_small A 65536) by lia.
  replace (A + 65536 * (B mod 65536)) with (A + (256 * (B mod 65536)) * 256) by ring.
  rewrite Z.div_add by lia. rewrite (Z.mul_comm 256 (B mod 65536)). rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma byte_pk2_2 : forall A B, 0 <= A < 65536 -> byte (pk2 A B) 2 = byte B 0.
Proof.
  intros A B H. unfold pk2, byte. change (256 ^ 2) with 65536. rewrite !Z.pow_0_r, !Z.div_1_r. rewrite (Z.mod_small A 65536) by lia.
  replace (A + 65536 * (B mod 65536)) with (A + (B mod 65536) * 65536) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small A 65536) by lia. rewrite Z.add_0_l. apply zA.
Qed.

Lemma byte_pk2_3 : forall A B, 0 <= A < 65536 -> byte (pk2 A B) 3 = byte B 1.
Proof.
  intros A B H. unfold pk2, byte. change (256 ^ 3) with 16777216. rewrite !Z.pow_1_r. rewrite (Z.mod_small A 65536) by lia.
  replace 16777216 with (65536 * 256) by reflexivity. rewrite <- Z.div_div by lia.
  replace (A + 65536 * (B mod 65536)) with (A + (B mod 65536) * 65536) by ring.
  rewrite Z.div_add by lia. rewrite (Z.div_small A 65536) by lia. rewrite Z.add_0_l. apply zB.
Qed.

(* the byte of a lane built from two halves of two source lanes *)
Lemma byte_pk2_half : forall a k0 b k1 t, 0 <= k0 <= 1 -> 0 <= k1 <= 1 -> 0 <= t < 4 ->
  byte (pk2 (half a k0) (half b k1)) t = if t <? 2 then byte a (2 * k0 + t) else byte b (2 * k1 + (t - 2)).
Proof.
  intros a k0 b k1 t Hk0 Hk1 Ht.
  assert (Hh : 0 <= half a k0 < 65536) by (unfold half; apply Z.mod_pos_bound; lia).
  assert (t = 0 \/ t = 1 \/ t = 2 \/ t = 3) as [-> | [-> | [-> | ->]]] by lia; cbn [Z.ltb Z.compare Z.sub Z.add]; cbv iota.
  - rewrite byte_pk2_0 by exact Hh. rewrite byte_half by lia. reflexivity.
  - rewrite byte_pk2_1 by exact Hh. rewrite byte_half by lia. reflexivity.
  - rewrite byte_pk2_2 by exact Hh. rewrite byte_half by lia. reflexivity.
  - rewrite byte_pk2_3 by exact Hh. rewrite byte_half by lia. reflexivity.
Qed.

(* ---------------- bytes of the unpack operations ---------------- *)
Ltac xb_case m :=
  assert (m = 0 \/ m = 1 \/ m = 2 \/ m = 3 \/ m = 4 \/ m = 5 \/ m = 6 \/ m = 7 \/ m = 8 \/ m = 9 \/ m = 10 \/ m = 11 \/ m = 12 \/ m = 13 \/ m = 14 \/ m = 15) as Hxb by lia;
  destruct Hxb as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]]]]]].

Ltac xb_op :=
  unfold xb; rewrite ?Znth_agen by (cbn; lia); unfold hsel;
  try (rewrite byte_pk2_half by (cbn -[Znth]; lia)); cbn -[Znth byte half]; try reflexivity.

Lemma unpacklo_epi16_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpacklo_epi16 X Y) m = xb (if (m / 2) mod 2 =? 0 then X else Y) (2 * (m / 4) + m mod 2).
Proof. intros X Y m Hm. unfold x86_mm_unpacklo_epi16. xb_case m; xb_op. Qed.

Lemma unpackhi_epi16_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpackhi_epi16 X Y) m = xb (if (m / 2) mod 2 =? 0 then X else Y) (8 + 2 * (m / 4) + m mod 2).
Proof. intros X Y m Hm. unfold x86_mm_unpackhi_epi16. xb_case m; xb_op. Qed.

Lemma unpacklo_epi32_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpacklo_epi32 X Y) m = xb (if (m / 4) mod 2 =? 0 then X else Y) (4 * (m / 8) + m mod 4).
Proof. intros X Y m Hm. unfold x86_mm_unpacklo_epi32. xb_case m; xb_op. Qed.

Lemma unpackhi_epi32_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpackhi_epi32 X Y) m = xb (if (m / 4) mod 2 =? 0 then X else Y) (8 + 4 * (m / 8) + m mod 4).
Proof. intros X Y m Hm. unfold x86_mm_unpackhi_epi32. xb_case m; xb_op. Qed.

Lemma unpacklo_epi64_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpacklo_epi64 X Y) m = (if m <? 8 then xb X m else xb Y (m - 8)).
Proof. intros X Y m Hm. unfold x86_mm_unpacklo_epi64. xb_case m; xb_op. Qed.

Lemma unpackhi_epi64_xb : forall X Y m, 0 <= m < 16 ->
  xb (x86_mm_unpackhi_epi64 X Y) m = (if m <? 8 then xb X (m + 8) else xb Y m).
Proof. intros X Y m Hm. unfold x86_mm_unpackhi_epi64. xb_case m; xb_op. Qed.
