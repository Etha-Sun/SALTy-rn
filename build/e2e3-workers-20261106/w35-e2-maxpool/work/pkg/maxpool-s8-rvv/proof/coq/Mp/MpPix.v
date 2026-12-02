(* MpPix: pixel-level facts: the 64-bit pointer advances of the outer loop do not wrap; the state hand-over to the next pixel. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic IntLib.
Import Snaive_C_Rules64.
From Mp Require Import MpModel MpModel2 MpLemmas MpLemmas2.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ptr_size_8 : ptr_size_Z = 8.
Proof. reflexivity. Qed.

(* input += input_increment (8 * step bytes) *)
Lemma pix_input : forall inp sp stp tl,
  0 <= inp -> inp + 8 * tl < 4611686018427387904 -> 0 <= stp -> 0 <= sp -> sp + stp <= tl ->
  unsigned_last_nbits (unsigned_last_nbits (inp + sp * 8) 64 + 8 * stp) 64 = inp + (sp + stp) * 8.
Proof.
  intros inp sp stp tl H1 H2 H3 H4 H5.
  rewrite (unsigned_last_nbits_eq (inp + sp * 8) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  rewrite (unsigned_last_nbits_eq (inp + sp * 8 + 8 * stp) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  lia.
Qed.

(* output += output_increment *)
Lemma pix_output : forall outp so oi len,
  0 <= outp -> outp + len < 4611686018427387904 -> 0 <= oi -> 0 <= so -> so + oi <= len ->
  unsigned_last_nbits (unsigned_last_nbits (outp + so) 64 + oi) 64 = outp + (so + oi).
Proof.
  intros outp so oi len H1 H2 H3 H4 H5.
  rewrite (unsigned_last_nbits_eq (outp + so) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  rewrite (unsigned_last_nbits_eq (outp + so + oi) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  lia.
Qed.

(* input_offset += input_pixel_stride *)
Lemma pix_inoff : forall ioff sp istr,
  0 <= ioff -> 0 <= istr -> 0 <= sp -> ioff + (sp + istr) < 4611686018427387904 ->
  unsigned_last_nbits (ioff + sp + istr) 64 = ioff + (sp + istr).
Proof.
  intros ioff sp istr H1 H2 H3 H4.
  rewrite (unsigned_last_nbits_eq (ioff + sp + istr) 64) by (change (2 ^ 64) with 18446744073709551616; lia).
  lia.
Qed.

(* the last pass count: k <= 0 forces g = mp_nx K *)
Lemma g_eq_nx : forall K g, 0 <= K -> 0 <= g -> g <= mp_nx K -> K - 9 - 9 * g <= 0 -> g = mp_nx K.
Proof.
  intros K g HK Hg Hn Hk. unfold mp_nx in *.
  destruct (Z_le_dec 0 ((K - 1) / 9)).
  - rewrite Z.max_r in * by lia.
    pose proof (Z.div_lt_upper_bound (K - 1) 9 (g + 1) ltac:(lia) ltac:(lia)). lia.
  - rewrite Z.max_l in * by lia. lia.
Qed.

Section Pix.
Variables (T F Out : list Z) (fb K ioff istride step oinc C P : Z).
Hypothesis Hctx : mp_ctx T F Out fb K ioff istride step oinc C P 0.

(* the state at the end of pixel p equals the state at the start of pixel p + 1 *)
Lemma pix_handover : forall sg lo hi p, 0 <= p -> p + 1 < P ->
  mp_state sg T F fb K ioff istride step oinc lo hi C Out p (mp_nx K) C =
  mp_state sg T F fb K ioff istride step oinc lo hi C Out (p + 1) 0 0.
Proof.
  intros sg lo hi p Hp0 Hp1.
  rewrite (state_end sg T F fb K ioff istride step oinc lo hi C P Out Hctx p ltac:(lia)).
  rewrite (state_0_0 sg T F fb K ioff istride step oinc lo hi C P Out Hctx (p + 1) ltac:(lia)).
  reflexivity.
Qed.

(* bounds of the pixel p + 1 (the next one) *)
Lemma pix_bounds : forall p, 0 <= p -> p + 1 < P ->
  (p + 1) * step <= Zlength T /\ (p + 1) * oinc <= (P - 1) * oinc /\ 0 <= (p + 1) * step /\ 0 <= (p + 1) * oinc /\
  ioff + (p + 1) * istride < mp_two62 /\ 0 <= (p + 1) * istride /\ 0 <= ioff /\ 0 <= istride.
Proof.
  intros p Hp0 Hp1.
  unfold mp_ctx in Hctx.
  destruct Hctx as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  unfold mp_kn in H19.
  assert (A1 : (p + 1) * step <= (P - 1) * step) by nia.
  assert (A2 : (p + 1) * oinc <= (P - 1) * oinc) by nia.
  assert (A3 : (p + 1) * istride <= (P - 1) * istride) by nia.
  assert (A4 : 0 <= (p + 1) * step) by nia.
  assert (A5 : 0 <= (p + 1) * oinc) by nia.
  assert (A6 : 0 <= (p + 1) * istride) by nia.
  assert (Hk : 1 <= Z.max K 1) by lia.
  repeat split; try lia.
Qed.
End Pix.
