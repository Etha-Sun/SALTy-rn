(* Register-value facts for the x16 SSE2 unit: lane ranges, colok of the network output and of the tail shifts,
   the bytes that the stores write. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From CommonLib Require Import CommonLib.
From SimpleC.SL Require Export Mem SeparationLogic.
Import ListNotations.
Local Open Scope Z_scope.

(* ---------------- lanes in range ---------------- *)
Lemma lokb_intro : forall X, Zlength X = 4 -> (forall j, 0 <= j < 4 -> 0 <= Znth j X 0 < 4294967296) -> xt_lokb X = true.
Proof.
  intros X Hl Hj. destruct X as [| a [| b [| c [| d [| e r]]]]]; try (rewrite Zlength_correct in Hl; cbn in Hl; lia).
  assert (Ha : 0 <= a < 4294967296) by (pose proof (Hj 0 ltac:(lia)) as H; exact H).
  assert (Hb : 0 <= b < 4294967296) by (pose proof (Hj 1 ltac:(lia)) as H; exact H).
  assert (Hc : 0 <= c < 4294967296) by (pose proof (Hj 2 ltac:(lia)) as H; exact H).
  assert (Hd : 0 <= d < 4294967296) by (pose proof (Hj 3 ltac:(lia)) as H; exact H).
  unfold xt_lokb. cbn.
  rewrite !andb_true_iff. repeat split; first [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma lokb_len : forall X, xt_lokb X = true -> Zlength X = 4.
Proof. intros X H. unfold xt_lokb in H. apply andb_true_iff in H. destruct H as [H _]. apply Z.eqb_eq in H. exact H. Qed.

Lemma lokb_nth : forall X j, xt_lokb X = true -> 0 <= j < 4 -> 0 <= Znth j X 0 < 4294967296.
Proof.
  intros X j H Hj. pose proof (lokb_len X H) as Hl.
  unfold xt_lokb in H. apply andb_true_iff in H. destruct H as [_ H]. rewrite forallb_forall in H.
  assert (Hin : In (Znth j X 0) X) by (unfold Znth; apply nth_In; rewrite Zlength_correct in Hl; lia).
  specialize (H _ Hin). apply andb_true_iff in H. destruct H as [H1 H2]. apply Z.leb_le in H1. apply Z.ltb_lt in H2. lia.
Qed.

Lemma pk2_range : forall a b, 0 <= pk2 a b < 4294967296.
Proof.
  intros. unfold pk2. pose proof (Z.mod_pos_bound a 65536 ltac:(lia)). pose proof (Z.mod_pos_bound b 65536 ltac:(lia)). nia.
Qed.

Lemma pk4_range : forall a b c d, 0 <= pk4 a b c d < 4294967296.
Proof.
  intros. unfold pk4. pose proof (Z.mod_pos_bound a 256 ltac:(lia)). pose proof (Z.mod_pos_bound b 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound c 256 ltac:(lia)). pose proof (Z.mod_pos_bound d 256 ltac:(lia)). nia.
Qed.

Ltac lok_tac :=
  apply lokb_intro; [ apply Zlength_agen; lia
                    | intros j Hj; rewrite Znth_agen by lia; first [ apply pk2_range | apply pk4_range | idtac ] ].

Lemma lokb_loadb : forall T i, xt_lokb (x86_mm_loadu_si128_b T i) = true.
Proof. intros. unfold x86_mm_loadu_si128_b, x86_word_b. lok_tac. Qed.

Lemma lokb_lo16 : forall X Y, xt_lokb (x86_mm_unpacklo_epi16 X Y) = true.
Proof. intros. unfold x86_mm_unpacklo_epi16. lok_tac. Qed.
Lemma lokb_hi16 : forall X Y, xt_lokb (x86_mm_unpackhi_epi16 X Y) = true.
Proof. intros. unfold x86_mm_unpackhi_epi16. lok_tac. Qed.

Lemma lokb_lo32 : forall X Y, xt_lokb X = true -> xt_lokb Y = true -> xt_lokb (x86_mm_unpacklo_epi32 X Y) = true.
Proof.
  intros X Y HX HY. unfold x86_mm_unpacklo_epi32. apply lokb_intro; [apply Zlength_agen; lia |].
  intros j Hj. rewrite Znth_agen by lia.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia; cbn -[Znth];
    first [ apply (lokb_nth X); [exact HX | cbn; lia] | apply (lokb_nth Y); [exact HY | cbn; lia] ].
Qed.

Lemma lokb_hi32 : forall X Y, xt_lokb X = true -> xt_lokb Y = true -> xt_lokb (x86_mm_unpackhi_epi32 X Y) = true.
Proof.
  intros X Y HX HY. unfold x86_mm_unpackhi_epi32. apply lokb_intro; [apply Zlength_agen; lia |].
  intros j Hj. rewrite Znth_agen by lia.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia; cbn -[Znth];
    first [ apply (lokb_nth X); [exact HX | cbn; lia] | apply (lokb_nth Y); [exact HY | cbn; lia] ].
Qed.

Lemma lokb_lo64 : forall X Y, xt_lokb X = true -> xt_lokb Y = true -> xt_lokb (x86_mm_unpacklo_epi64 X Y) = true.
Proof.
  intros X Y HX HY. unfold x86_mm_unpacklo_epi64. apply lokb_intro; [apply Zlength_agen; lia |].
  intros j Hj. rewrite Znth_agen by lia.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia; cbn -[Znth];
    first [ apply (lokb_nth X); [exact HX | cbn; lia] | apply (lokb_nth Y); [exact HY | cbn; lia] ].
Qed.

Lemma lokb_hi64 : forall X Y, xt_lokb X = true -> xt_lokb Y = true -> xt_lokb (x86_mm_unpackhi_epi64 X Y) = true.
Proof.
  intros X Y HX HY. unfold x86_mm_unpackhi_epi64. apply lokb_intro; [apply Zlength_agen; lia |].
  intros j Hj. rewrite Znth_agen by lia.
  assert (j = 0 \/ j = 1 \/ j = 2 \/ j = 3) as [-> | [-> | [-> | ->]]] by lia; cbn -[Znth];
    first [ apply (lokb_nth X); [exact HX | cbn; lia] | apply (lokb_nth Y); [exact HY | cbn; lia] ].
Qed.

Lemma lokb_xn2 : forall L k, xt_lokb (xn2 L k) = true.
Proof. intros L k. unfold xn2. repeat match goal with |- context [if ?c then _ else _] => destruct c end; first [apply lokb_lo16 | apply lokb_hi16]. Qed.

Lemma lokb_xn1 : forall L k, xt_lokb (xn1 L k) = true.
Proof.
  intros L k. unfold xn1. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [apply lokb_lo32 | apply lokb_hi32]; apply lokb_xn2.
Qed.

Lemma lokb_xn0 : forall L k, xt_lokb (xn0 L k) = true.
Proof.
  intros L k. unfold xn0. repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    first [apply lokb_lo64 | apply lokb_hi64]; apply lokb_xn1.
Qed.

(* ---------------- colok of the network output ---------------- *)
Lemma half_div2 : forall m, 0 <= m -> 0 <= m / 2 /\ m mod 2 = m - 2 * (m / 2) /\ 0 <= m mod 2 < 2.
Proof.
  intros m Hm. pose proof (Z.div_mod m 2 ltac:(lia)) as H. pose proof (Z.mod_pos_bound m 2 ltac:(lia)) as H2.
  pose proof (Z.div_pos m 2 Hm ltac:(lia)) as H3. repeat split; lia.
Qed.

Lemma xt_colok_net : forall IN IS g irow n c (L : Z -> list Z),
  xt_bytes IN = 1 -> 0 <= n <= 8 -> 0 <= c < 8 ->
  (forall r, 0 <= r < n -> forall k, 0 <= k < 16 -> xb (L r) k = Znth ((irow + r) * IS + 16 * g + k) IN 0) ->
  xt_colok IN IS (8 * g + c) irow n (xn0 L c) = 1.
Proof.
  intros IN IS g irow n c L Hb Hn Hc H.
  apply xt_colok_intro; [lia | apply lokb_xn0 |].
  intros m Hm. rewrite xt_net_xb by lia.
  destruct (half_div2 m ltac:(lia)) as (H1 & H2 & H3).
  assert (Hr : m / 2 < n).
  { apply Z.div_lt_upper_bound; lia. }
  rewrite (H (m / 2) ltac:(lia) (2 * c + m mod 2) ltac:(lia)).
  f_equal. ring.
Qed.
