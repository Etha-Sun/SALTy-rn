(* MpHvxCtx: the HVX units use the context with the over-read slack w = 127 (xnn_load_tail reads the whole 128-byte window);
   ctx_weak0 (MpX86Ctx.v) turns it into the w = 0 context, rowsw is the slack-w row window of a table entry. *)
From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From Mp Require Import MpModel MpModel2 MpX86Ctx.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rowsw : forall T F Out fb K io is st oi C P w p e,
  mp_ctx T F Out fb K io is st oi C P w -> 0 <= p < P -> 0 <= e < mp_kn K ->
  fb <= mp_addr T io is st p e /\ mp_addr T io is st p e + C + w <= fb + Zlength F.
Proof.
  intros T F Out fb K io is st oi C P w p e H Hp He. unfold mp_ctx in H.
  destruct H as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19 & H20 & H21 & H22).
  exact (H22 p e Hp He).
Qed.
