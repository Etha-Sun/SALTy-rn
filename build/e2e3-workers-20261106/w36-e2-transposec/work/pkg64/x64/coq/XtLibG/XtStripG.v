(* One strip of an RVV transpose target for any element size E: the store of field f of a strided segment load (byte flavour)
   advances the output state xt_partf from f to f + 1.  Generalises XtLib/XtStrip.v and XtStrip2.v (E = 2). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From VektoRvv Require Import RvvModel.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtPhase XtRvvLane XtStrip.
From XtLibG Require Import XtRvvLaneG.
Local Open Scope Z_scope.

Lemma xt_vse_bytes_eqE : forall E N nf f vl off IS IN T jm ir,
  1 <= E -> 0 <= vl -> vl <= N -> 0 <= f -> f < nf -> xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = E * jm + ir * IS ->
  rv_vse_bytes_list E vl (rv_vget_list N f (rv_ustrided_tupleG 1 E nf N vl off IS IN T)) =
  xt_gen (E * vl) (fun m => Znth ((ir + m / E) * IS + E * (jm + f) + m mod E) IN 0).
Proof.
  intros E N nf f vl off IS IN T jm ir HE Hvl HvN Hf Hfnf Hb HIS0 HIS1 Hoff.
  apply xt_gen_ext.
  - rewrite Zlength_xt_gen by nia. unfold rv_vse_bytes_list. rewrite Zlength_vgen by nia. reflexivity.
  - intros k Hk. unfold rv_vse_bytes_list at 1 in Hk. rewrite Zlength_vgen in Hk by nia.
    rewrite xt_vse_laneE by (try assumption; lia).
    rewrite Znth_xt_gen by nia.
    assert (Hd : (k / E) * rv_decode_ustride IS = (k / E) * IS).
    { destruct HIS1 as [H | H].
      - assert (Hdec : rv_decode_ustride IS = IS).
        { unfold rv_decode_ustride. rewrite Z.mod_small by lia.
          destruct (Z.ltb_spec IS 9223372036854775808) as [H2 | H2]; [reflexivity | lia]. }
        rewrite Hdec. reflexivity.
      - assert (Hk0 : k / E = 0) by (apply Z.div_small; subst vl; lia). rewrite Hk0. lia. }
    rewrite Hd, Hoff. f_equal. ring.
Qed.

Lemma xt_vse_stepE : forall E N nf f vl off IS IN OLD bw bh os jm ir T,
  1 <= E -> 1 <= bw -> 1 <= bh -> (bw = 1 \/ E * bh <= os) -> Zlength OLD = xt_nout E bw bh os ->
  0 <= jm -> 0 <= ir -> 1 <= vl -> vl <= N -> ir + vl <= bh -> 0 <= f -> f < 4 -> f < nf -> jm + f < bw ->
  xt_bytes IN = 1 -> 0 <= IS -> (IS < 2 ^ 63 \/ vl = 1) -> off = E * jm + ir * IS ->
  xt_put (xt_partf E 4 IN OLD bw bh IS os jm ir vl f) ((jm + f) * os + E * ir)
         (rv_vse_bytes_list E vl (rv_vget_list N f (rv_ustrided_tupleG 1 E nf N vl off IS IN T)))
  = xt_partf E 4 IN OLD bw bh IS os jm ir vl (f + 1).
Proof.
  intros E N nf f vl off IS IN OLD bw bh os jm ir T HE Hbw Hbh Hos HN Hjm Hir Hvl HvN Hirb Hf HfW Hfnf Hjf Hb HIS0 HIS1 Hoff.
  rewrite (xt_vse_bytes_eqE E N nf f vl off IS IN T jm ir) by (try assumption; lia).
  apply xt_partf_step; try assumption; try lia; reflexivity.
Qed.
