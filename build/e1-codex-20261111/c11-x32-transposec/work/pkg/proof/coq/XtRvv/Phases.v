From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
From AUXLib Require Import ListLib.
From XtRvv Require Import NeonModel Memory.
Local Open Scope Z_scope.

Lemma xt_mpart_advance : forall I old w h is_ os c,
  0<=os -> 0<=c -> xt_mpart I old w h is_ os c h =
  xt_mpart I old w h is_ os (c+2) 0.
Proof.
  intros I old w h is_ os c Hs Hc. unfold xt_mpart.
  apply xt_opt_ext.
  - rewrite !xt_mgen_length by apply Zlength_nonneg. reflexivity.
  - intros k Hk. rewrite xt_mgen_length in Hk by apply Zlength_nonneg.
    rewrite !xt_mgen_nth by assumption.
    set (j:=if w=?1 then 0 else k/(os/4)).
    set (i:=if w=?1 then k else k mod(os/4)).
    assert(Hi:0<=i).
    { unfold i. destruct (w=?1);[lia|].
      assert(Hd:0<=os/4) by (apply Z.div_pos;lia).
      destruct (Z.eq_dec (os/4) 0) as [E|E].
      - rewrite E,Zmod_0_r. lia.
      - pose proof(Z.mod_pos_bound k (os/4) ltac:(lia)). lia. }
    assert(Ei:(i<?0)=false) by (apply Z.ltb_ge;lia).
    destruct (Z.ltb_spec j w);[|reflexivity].
    destruct (Z.ltb_spec i h);[|reflexivity].
    simpl. rewrite Ei, Bool.andb_false_r, Bool.orb_false_r.
    destruct (Z.ltb_spec j c);destruct (Z.ltb_spec j (c+2));
      simpl;try reflexivity;lia.
Qed.
Lemma xt_mpart_finished : forall I old w h is_ os c,
  w<=c -> xt_mpart I old w h is_ os c 0=xt_result I old w h is_ os.
Proof.
  intros I old w h is_ os c Hc. unfold xt_result,xt_mpart.
  f_equal. apply functional_extensionality. intros k.
  set (j:=if w=?1 then 0 else k/(os/4)).
  set (i:=if w=?1 then k else k mod(os/4)).
  destruct (Z.ltb_spec j w);[|reflexivity].
  destruct (Z.ltb_spec i h);[|reflexivity].
  simpl. destruct (Z.ltb_spec j c);[reflexivity|lia].
Qed.
Print Assumptions xt_mpart_advance.
Print Assumptions xt_mpart_finished.
