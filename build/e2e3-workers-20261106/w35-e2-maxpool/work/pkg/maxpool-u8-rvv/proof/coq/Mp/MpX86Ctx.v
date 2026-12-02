(* MpX86Ctx: the x86 units use the context with the over-read slack w = 15; the RVV lemmas are stated for w = 0, so:
   ctx_weak0 turns the w = 15 context into the w = 0 one, rows15 is the slack-15 row window of a table entry. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2.
Import ListNotations.
Local Open Scope Z_scope.

Lemma ctx_weak0 : forall T F Out fb K io is st oi C P w,
  mp_ctx T F Out fb K io is st oi C P w -> mp_ctx T F Out fb K io is st oi C P 0.
Proof.
  intros T F Out fb K io is st oi C P w H. unfold mp_ctx in *.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  repeat split; try assumption; try lia.
  all: try (unfold mp_rows_ok in H22; pose proof (H22 p e H H0); lia).
Qed.

Lemma ctxu_weak0 : forall T F Out fb K io is st oi C P w,
  mp_ctxu T F Out fb K io is st oi C P w -> mp_ctxu T F Out fb K io is st oi C P 0.
Proof.
  intros T F Out fb K io is st oi C P w [H1 H2]. split; [eapply ctx_weak0; eassumption | assumption].
Qed.

Lemma rows15 : forall T F Out fb K io is st oi C P p e,
  mp_ctx T F Out fb K io is st oi C P 15 -> 0 <= p < P -> 0 <= e < mp_kn K ->
  fb <= mp_addr T io is st p e /\ mp_addr T io is st p e + C + 15 <= fb + Zlength F.
Proof.
  intros T F Out fb K io is st oi C P p e H Hp He. unfold mp_ctx in H.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  exact (H22 p e Hp He).
Qed.
