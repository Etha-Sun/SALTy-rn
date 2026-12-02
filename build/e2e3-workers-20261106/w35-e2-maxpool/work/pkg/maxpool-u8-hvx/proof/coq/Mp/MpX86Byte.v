(* MpX86Byte: byte-lane semantics of the SSE operations used by the x86 maxpool kernels (loadu, set1, max/min epi8 / epu8):
   bsel of the result lane = the lane function of the operands' bytes. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From X86Lib Require Import X86Base X86Lib.
From Mp Require Import MpModel MpModel2 MpX86.
Import ListNotations.
Local Open Scope Z_scope.

Lemma byte_range : forall w k, 0 <= X86Base.byte w k < 256.
Proof. intros. unfold X86Base.byte. apply Z.mod_pos_bound. lia. Qed.

Lemma s8_bsel : forall x, s8 (x mod 256) = s8 (X86Base.byte x 0).
Proof. intros. unfold X86Base.byte. change (256 ^ 0) with 1. rewrite Z.div_1_r. reflexivity. Qed.

(* bsel of a 4-lane register built lane-wise by agen *)
Lemma bsel_agen : forall (g : Z -> Z) k, 0 <= k < 16 -> bsel (agen 4 g) k = X86Base.byte (g (k / 4)) (k mod 4).
Proof.
  intros g k Hk. unfold bsel. rewrite Znth_agen by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  reflexivity.
Qed.

Lemma bsel_loadu : forall T i k, 0 <= k < 16 -> bsel (x86_mm_loadu_si128_b T i) k = Znth (i + k) T 0 mod 256.
Proof.
  intros T i k Hk. unfold x86_mm_loadu_si128_b. rewrite bsel_agen by assumption. unfold x86_word_b.
  pose proof (byte_pk4_all (Znth (i + 4 * (k / 4)) T 0) (Znth (i + 4 * (k / 4) + 1) T 0) (Znth (i + 4 * (k / 4) + 2) T 0) (Znth (i + 4 * (k / 4) + 3) T 0)) as (B0 & B1 & B2 & B3).
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  pose proof (Z.div_mod k 4 ltac:(lia)) as D.
  destruct Hm as [E | [E | [E | E]]]; rewrite E.
  - rewrite B0. replace (i + 4 * (k / 4)) with (i + k) by lia. reflexivity.
  - rewrite B1. replace (i + 4 * (k / 4) + 1) with (i + k) by lia. reflexivity.
  - rewrite B2. replace (i + 4 * (k / 4) + 2) with (i + k) by lia. reflexivity.
  - rewrite B3. replace (i + 4 * (k / 4) + 3) with (i + k) by lia. reflexivity.
Qed.

Lemma bsel_set1 : forall v k, 0 <= k < 16 -> bsel (x86_mm_set1_epi8 v) k = v mod 256.
Proof.
  intros v k Hk. unfold x86_mm_set1_epi8. rewrite bsel_agen by assumption.
  pose proof (byte_pk4_all v v v v) as (B0 & B1 & B2 & B3).
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  destruct Hm as [E | [E | [E | E]]]; rewrite E; assumption.
Qed.

(* lane operations: the result X86Base.byte of a 4-X86Base.byte packed lane function *)
Lemma bsel_lw2 : forall (f : Z -> Z -> Z) (A B : list Z) k, 0 <= k < 16 ->
  (forall a b, exists r0 r1 r2 r3, f a b = pk4 r0 r1 r2 r3 /\ r0 mod 256 = X86Base.byte (f a b) 0 /\ True) ->
  True.
Proof. auto. Qed.

Lemma bsel_max_epu8 : forall A B k, 0 <= k < 16 -> bsel (x86_mm_max_epu8 A B) k = Z.max (bsel A k) (bsel B k).
Proof.
  intros A B k Hk. unfold x86_mm_max_epu8, lw2. rewrite bsel_agen by assumption.
  unfold l_max_epu8, lb2.
  pose proof (byte_pk4_all (Z.max (X86Base.byte (Znth (k / 4) A 0) 0) (X86Base.byte (Znth (k / 4) B 0) 0)) (Z.max (X86Base.byte (Znth (k / 4) A 0) 1) (X86Base.byte (Znth (k / 4) B 0) 1))
    (Z.max (X86Base.byte (Znth (k / 4) A 0) 2) (X86Base.byte (Znth (k / 4) B 0) 2)) (Z.max (X86Base.byte (Znth (k / 4) A 0) 3) (X86Base.byte (Znth (k / 4) B 0) 3))) as (B0 & B1 & B2 & B3).
  unfold bsel.
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  pose proof (byte_range (Znth (k / 4) A 0) 0) as RA0. pose proof (byte_range (Znth (k / 4) A 0) 1) as RA1.
  pose proof (byte_range (Znth (k / 4) A 0) 2) as RA2. pose proof (byte_range (Znth (k / 4) A 0) 3) as RA3.
  pose proof (byte_range (Znth (k / 4) B 0) 0) as RB0. pose proof (byte_range (Znth (k / 4) B 0) 1) as RB1.
  pose proof (byte_range (Znth (k / 4) B 0) 2) as RB2. pose proof (byte_range (Znth (k / 4) B 0) 3) as RB3.
  destruct Hm as [E | [E | [E | E]]]; rewrite E.
  - rewrite B0. apply Z.mod_small. lia.
  - rewrite B1. apply Z.mod_small. lia.
  - rewrite B2. apply Z.mod_small. lia.
  - rewrite B3. apply Z.mod_small. lia.
Qed.

Lemma bsel_min_epu8 : forall A B k, 0 <= k < 16 -> bsel (x86_mm_min_epu8 A B) k = Z.min (bsel A k) (bsel B k).
Proof.
  intros A B k Hk. unfold x86_mm_min_epu8, lw2. rewrite bsel_agen by assumption.
  unfold l_min_epu8, lb2.
  pose proof (byte_pk4_all (Z.min (X86Base.byte (Znth (k / 4) A 0) 0) (X86Base.byte (Znth (k / 4) B 0) 0)) (Z.min (X86Base.byte (Znth (k / 4) A 0) 1) (X86Base.byte (Znth (k / 4) B 0) 1))
    (Z.min (X86Base.byte (Znth (k / 4) A 0) 2) (X86Base.byte (Znth (k / 4) B 0) 2)) (Z.min (X86Base.byte (Znth (k / 4) A 0) 3) (X86Base.byte (Znth (k / 4) B 0) 3))) as (B0 & B1 & B2 & B3).
  unfold bsel.
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  pose proof (byte_range (Znth (k / 4) A 0) 0) as RA0. pose proof (byte_range (Znth (k / 4) A 0) 1) as RA1.
  pose proof (byte_range (Znth (k / 4) A 0) 2) as RA2. pose proof (byte_range (Znth (k / 4) A 0) 3) as RA3.
  pose proof (byte_range (Znth (k / 4) B 0) 0) as RB0. pose proof (byte_range (Znth (k / 4) B 0) 1) as RB1.
  pose proof (byte_range (Znth (k / 4) B 0) 2) as RB2. pose proof (byte_range (Znth (k / 4) B 0) 3) as RB3.
  destruct Hm as [E | [E | [E | E]]]; rewrite E.
  - rewrite B0. apply Z.mod_small. lia.
  - rewrite B1. apply Z.mod_small. lia.
  - rewrite B2. apply Z.mod_small. lia.
  - rewrite B3. apply Z.mod_small. lia.
Qed.

Lemma s8_mod_id : forall x, -128 <= x <= 127 -> s8 (x mod 256) = x.
Proof.
  intros x H. unfold s8.
  destruct (Z_le_dec 0 x).
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x 128); lia.
  - assert (Hm : x mod 256 = x + 256) by (pose proof (Z.mod_pos_bound x 256 ltac:(lia)); pose proof (Z.div_mod x 256 ltac:(lia)); lia).
    rewrite Hm. destruct (Z.ltb_spec (x + 256) 128); lia.
Qed.

Lemma s8_range_b : forall b, -128 <= s8 b <= 127 \/ (b < 0 \/ 256 <= b).
Proof. intros b. unfold s8. destruct (Z.ltb_spec b 128); lia. Qed.

Lemma s8_byte_range : forall w k, -128 <= s8 (X86Base.byte w k) <= 127.
Proof.
  intros w k. pose proof (byte_range w k). unfold s8. destruct (Z.ltb_spec (X86Base.byte w k) 128); lia.
Qed.

Lemma bsel_max_epi8 : forall A B k, 0 <= k < 16 -> s8 (bsel (x86_mm_max_epi8 A B) k) = Z.max (s8 (bsel A k)) (s8 (bsel B k)).
Proof.
  intros A B k Hk. unfold x86_mm_max_epi8, lw2. rewrite bsel_agen by assumption.
  unfold l_max_epi8, lb2s.
  pose proof (byte_pk4_all (Z.max (s8 (X86Base.byte (Znth (k / 4) A 0) 0)) (s8 (X86Base.byte (Znth (k / 4) B 0) 0)))
    (Z.max (s8 (X86Base.byte (Znth (k / 4) A 0) 1)) (s8 (X86Base.byte (Znth (k / 4) B 0) 1)))
    (Z.max (s8 (X86Base.byte (Znth (k / 4) A 0) 2)) (s8 (X86Base.byte (Znth (k / 4) B 0) 2)))
    (Z.max (s8 (X86Base.byte (Znth (k / 4) A 0) 3)) (s8 (X86Base.byte (Znth (k / 4) B 0) 3)))) as (B0 & B1 & B2 & B3).
  unfold bsel.
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  pose proof (s8_byte_range (Znth (k / 4) A 0) 0). pose proof (s8_byte_range (Znth (k / 4) A 0) 1).
  pose proof (s8_byte_range (Znth (k / 4) A 0) 2). pose proof (s8_byte_range (Znth (k / 4) A 0) 3).
  pose proof (s8_byte_range (Znth (k / 4) B 0) 0). pose proof (s8_byte_range (Znth (k / 4) B 0) 1).
  pose proof (s8_byte_range (Znth (k / 4) B 0) 2). pose proof (s8_byte_range (Znth (k / 4) B 0) 3).
  destruct Hm as [E | [E | [E | E]]]; rewrite E.
  - rewrite B0. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B1. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B2. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B3. rewrite s8_mod_id by lia. reflexivity.
Qed.

Lemma bsel_min_epi8 : forall A B k, 0 <= k < 16 -> s8 (bsel (x86_mm_min_epi8 A B) k) = Z.min (s8 (bsel A k)) (s8 (bsel B k)).
Proof.
  intros A B k Hk. unfold x86_mm_min_epi8, lw2. rewrite bsel_agen by assumption.
  unfold l_min_epi8, lb2s.
  pose proof (byte_pk4_all (Z.min (s8 (X86Base.byte (Znth (k / 4) A 0) 0)) (s8 (X86Base.byte (Znth (k / 4) B 0) 0)))
    (Z.min (s8 (X86Base.byte (Znth (k / 4) A 0) 1)) (s8 (X86Base.byte (Znth (k / 4) B 0) 1)))
    (Z.min (s8 (X86Base.byte (Znth (k / 4) A 0) 2)) (s8 (X86Base.byte (Znth (k / 4) B 0) 2)))
    (Z.min (s8 (X86Base.byte (Znth (k / 4) A 0) 3)) (s8 (X86Base.byte (Znth (k / 4) B 0) 3)))) as (B0 & B1 & B2 & B3).
  unfold bsel.
  assert (Hm : k mod 4 = 0 \/ k mod 4 = 1 \/ k mod 4 = 2 \/ k mod 4 = 3) by (pose proof (Z.mod_pos_bound k 4 ltac:(lia)); lia).
  pose proof (s8_byte_range (Znth (k / 4) A 0) 0). pose proof (s8_byte_range (Znth (k / 4) A 0) 1).
  pose proof (s8_byte_range (Znth (k / 4) A 0) 2). pose proof (s8_byte_range (Znth (k / 4) A 0) 3).
  pose proof (s8_byte_range (Znth (k / 4) B 0) 0). pose proof (s8_byte_range (Znth (k / 4) B 0) 1).
  pose proof (s8_byte_range (Znth (k / 4) B 0) 2). pose proof (s8_byte_range (Znth (k / 4) B 0) 3).
  destruct Hm as [E | [E | [E | E]]]; rewrite E.
  - rewrite B0. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B1. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B2. rewrite s8_mod_id by lia. reflexivity.
  - rewrite B3. rewrite s8_mod_id by lia. reflexivity.
Qed.

Lemma set1_sl8 : forall v, x86_mm_set1_epi8 (signed_last_nbits v 8) = x86_mm_set1_epi8 v.
Proof.
  intros v. unfold x86_mm_set1_epi8.
  assert (E : signed_last_nbits v 8 mod 256 = v mod 256).
  { unfold signed_last_nbits. change (2 ^ 8) with 256. change (2 ^ (8 - 1)) with 128.
    destruct (Coqlib.zlt (v mod 256) 128).
    - apply Z.mod_mod; lia.
    - replace (v mod 256 - 256) with (v mod 256 + (-1) * 256) by lia. rewrite Z.mod_add by lia. apply Z.mod_mod; lia. }
  unfold pk4. rewrite E. reflexivity.
Qed.
