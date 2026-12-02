(* MpX86Rel: relation lemmas of the partially initialised padded load of xnn_load_tail_safe. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From X86Lib Require Import X86Base X86Lib.
From Mp Require Import MpModel MpModel2 MpX86.
Import ListNotations.
Local Open Scope Z_scope.

Lemma Zlength_some_all : forall (T : list Z), Zlength (some_all T) = Zlength T.
Proof. intros. unfold some_all. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_some_pre : forall (L : list Z) u k, 0 <= k < Zlength L -> Znth k (some_pre L u) None = Some (Znth k L 0).
Proof.
  intros L u k Hk. unfold some_pre. fold (some_all L).
  rewrite app_Znth1 by (rewrite Zlength_some_all; lia).
  apply Znth_some_all. exact Hk.
Qed.

Lemma rel_to_tail_rel : forall T i c R, 0 <= i -> 0 < c -> c <= 16 -> i + c <= Zlength T ->
  x86_mm_loadu_si128_mix_rel 0 (some_pre (sublist i (i + c) T) (16 - c)) R -> mp_tail_rel T i c R.
Proof.
  intros T i c R Hi Hc Hc16 HT [HR H].
  split; [exact HR|]. split.
  - intros j Hj. exact (proj1 (H j 0 Hj ltac:(lia))).
  - intros k Hk.
    assert (Hj : 0 <= k / 4 < 4) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (Ht : 0 <= k mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    destruct (H (k / 4) (k mod 4) Hj Ht) as [_ Hb].
    unfold x86_mixb_ok in Hb.
    assert (Hk2 : 0 + 4 * (k / 4) + k mod 4 = k) by (pose proof (Z.div_mod k 4 ltac:(lia)); lia).
    rewrite Hk2 in Hb.
    rewrite Znth_some_pre in Hb by (rewrite Zlength_sublist; lia).
    rewrite Znth_sublist in Hb by lia.
    replace (k + i) with (i + k) in Hb by lia.
    unfold bsel. exact Hb.
Qed.

Lemma sublist_empty_t : forall (T : list Z) i t, t = 0 -> sublist i (i + t) T = nil.
Proof.
  intros T i t H. subst t. unfold sublist. replace (i + 0) with i by lia. apply skipn_all2. apply firstn_le_length.
Qed.
