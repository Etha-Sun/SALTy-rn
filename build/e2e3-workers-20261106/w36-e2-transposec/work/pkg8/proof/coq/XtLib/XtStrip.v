(* One strip of the x16 RVV target: the store of field f of a strided segment load (byte flavour) advances the output state
   xt_partf from f to f + 1; after all nf = min(bw - jm, 4) fields the state is xt_part at row ir + vl. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtPhase XtRvvLane.
Local Open Scope Z_scope.

Lemma xt_vse_bytes_eq : forall N nf f vl off IS IN T jm ir,
  0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = 2 * jm + ir * IS ->
  rv_vse_bytes_list 2 vl (rv_vget_list N f (rv_ustrided_tupleG 1 2 nf N vl off IS IN T)) =
  xt_gen (2 * vl) (fun m => Znth ((ir + m / 2) * IS + 2 * (jm + f) + m mod 2) IN 0).
Proof.
  intros N nf f vl off IS IN T jm ir Hvl HvN Hf Hfnf Hb HIS0 HIS1 Hoff.
  apply xt_gen_ext.
  - rewrite Zlength_xt_gen by lia. unfold rv_vse_bytes_list. rewrite Zlength_vgen by lia. reflexivity.
  - intros k Hk. unfold rv_vse_bytes_list at 1 in Hk. rewrite Zlength_vgen in Hk by lia.
    rewrite xt_vse_lane by (try assumption; lia).
    rewrite Znth_xt_gen by lia.
    assert (Hd : (k / 2) * rv_decode_ustride IS = (k / 2) * IS).
    { destruct HIS1 as [H | H].
      - assert (Hdec : rv_decode_ustride IS = IS).
        { unfold rv_decode_ustride. rewrite Z.mod_small by lia.
          destruct (Z.ltb_spec IS 9223372036854775808) as [H2 | H2]; [reflexivity | lia]. }
        rewrite Hdec. reflexivity.
      - assert (Hk0 : k / 2 = 0) by (apply Z.div_small; lia). rewrite Hk0. lia. }
    rewrite Hd, Hoff. f_equal. nia.
Qed.

Lemma xt_vse_step : forall N nf f vl off IS IN OLD bw bh os jm ir T,
  1 <= bw -> 1 <= bh -> (bw = 1 \/ 2 * bh <= os) -> Zlength OLD = xt_nout 2 bw bh os ->
  0 <= jm -> 0 <= ir -> 1 <= vl -> vl <= N -> ir + vl <= bh -> 0 <= f -> f < 4 -> f < nf -> jm + f < bw ->
  xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = 2 * jm + ir * IS ->
  xt_put (xt_partf 2 4 IN OLD bw bh IS os jm ir vl f) ((jm + f) * os + 2 * ir)
         (rv_vse_bytes_list 2 vl (rv_vget_list N f (rv_ustrided_tupleG 1 2 nf N vl off IS IN T)))
  = xt_partf 2 4 IN OLD bw bh IS os jm ir vl (f + 1).
Proof.
  intros N nf f vl off IS IN OLD bw bh os jm ir T Hbw Hbh Hos HN Hjm Hir Hvl HvN Hirb Hf HfW Hfnf Hjf Hb HIS0 HIS1 Hoff.
  rewrite (xt_vse_bytes_eq N nf f vl off IS IN T jm ir) by (try assumption; lia).
  apply xt_partf_step; try assumption; try lia; reflexivity.
Qed.
