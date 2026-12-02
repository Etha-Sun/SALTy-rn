(* CommonLibV170: v1.7.0 additions to the ISA-independent helper library (common/).  The v1.6.x files are unchanged; this file only adds
     * le_word      : the little-endian unsigned word read by XNNPACK's unaligned_load_u64 (src/xnnpack/unaligned.h:107)
     * mc_window     : the byte window [i, i+n) that libc memcpy copies
     * mc_to_u/mc_to_s : the cell view of a copied byte in an unsigned-char / signed-char array
   Faithfulness evidence: lib/common/check_v170.py executes the ORIGINAL unaligned_load_u64 body and the real libc memcpy. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From CommonLib Require Import CommonLib.
Import ListNotations.
Local Open Scope Z_scope.

(* little endian word of n bytes starting at cell i; a cell is read through its low 8 bits (works for Char and UChar arrays) *)
Fixpoint le_word_aux (T : list Z) (i : Z) (k : nat) : Z :=
  match k with O => 0 | S k' => (Znth i T 0) mod 256 + 256 * le_word_aux T (i + 1) k' end.
Definition le_word (T : list Z) (i n : Z) : Z := le_word_aux T i (Z.to_nat n).

Lemma le_word_aux_range : forall k T i, 0 <= le_word_aux T i k < 256 ^ Z.of_nat k.
Proof.
  induction k as [|k IH]; intros T i; cbn [le_word_aux].
  - cbn. lia.
  - pose proof (IH T (i + 1)) as H. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    pose proof (Z.mod_pos_bound (Znth i T 0) 256 ltac:(lia)) as Hb. lia.
Qed.
Lemma le_word_range : forall T i n, 0 <= n -> 0 <= le_word T i n < 256 ^ n.
Proof.
  intros T i n Hn. unfold le_word. pose proof (le_word_aux_range (Z.to_nat n) T i) as H.
  rewrite Z2Nat.id in H by lia. exact H.
Qed.
Lemma le_word_range64 : forall T i, 0 <= le_word T i 8 < 18446744073709551616.
Proof. intros. pose proof (le_word_range T i 8 ltac:(lia)) as H. change (256 ^ 8) with 18446744073709551616 in H. exact H. Qed.

Definition mc_window (T : list Z) (i n : Z) : list Z := firstn (Z.to_nat n) (skipn (Z.to_nat i) T).
Definition mc_to_u (L : list Z) : list Z := map (fun x => x mod 256) L.
Definition mc_to_s (L : list Z) : list Z := map s8c L.

Lemma Zlength_mc_window : forall T i n, 0 <= i -> 0 <= n -> i + n <= Zlength T -> Zlength (mc_window T i n) = n.
Proof.
  intros T i n Hi Hn H. unfold mc_window. rewrite Zlength_correct in *.
  rewrite length_firstn, length_skipn. lia.
Qed.
Lemma Zlength_mc_to_u : forall L, Zlength (mc_to_u L) = Zlength L.
Proof. intros. unfold mc_to_u. rewrite !Zlength_correct, length_map. reflexivity. Qed.
Lemma Zlength_mc_to_s : forall L, Zlength (mc_to_s L) = Zlength L.
Proof. intros. unfold mc_to_s. rewrite !Zlength_correct, length_map. reflexivity. Qed.
(* converting a byte already in [0,256) to the unsigned view is the identity, and s8c is the signed view of the same byte *)
Lemma mc_to_u_id : forall L, (forall x, In x L -> 0 <= x < 256) -> mc_to_u L = L.
Proof.
  intros L H. unfold mc_to_u. induction L as [|a L IH]; simpl; [reflexivity|].
  rewrite Z.mod_small by (apply H; simpl; auto). f_equal. apply IH. intros x Hx. apply H. simpl. auto.
Qed.
Lemma mc_to_s_id : forall L, (forall x, In x L -> -128 <= x < 128) -> mc_to_s L = L.
Proof.
  intros L H. unfold mc_to_s. induction L as [|a L IH]; simpl; [reflexivity|].
  assert (Ha : -128 <= a < 128) by (apply H; simpl; auto).
  unfold s8c at 1. replace ((a + 128) mod 256 - 128) with a by (rewrite Z.mod_small by lia; lia).
  f_equal. apply IH. intros x Hx. apply H. simpl. auto.
Qed.
