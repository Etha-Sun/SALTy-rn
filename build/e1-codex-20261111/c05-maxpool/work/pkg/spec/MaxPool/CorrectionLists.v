From Coq Require Import ZArith List Lia.
From MaxPool Require Export CorrectionState.
Local Open Scope Z_scope.

Lemma c05_update_length : forall before after done,
  Zlength before=Zlength after -> 0<=done<=Zlength before ->
  Zlength(c05_update_prefix before after done)=Zlength before.
Proof.
  intros;unfold c05_update_prefix;rewrite Zlength_app,!Zlength_sublist by lia;lia.
Qed.

Lemma c05_update_zero : forall before after,
  c05_update_prefix before after 0=before.
Proof.
  intros;unfold c05_update_prefix;rewrite (Zsublist_nil after 0 0) by lia.
  rewrite sublist_self by reflexivity;reflexivity.
Qed.

Lemma c05_update_end : forall before after,
  Zlength before=Zlength after ->
  c05_update_prefix before after (Zlength before)=after.
Proof.
  intros;unfold c05_update_prefix;rewrite (Zsublist_nil before (Zlength before) (Zlength before)) by lia.
  rewrite app_nil_r,sublist_self by assumption;reflexivity.
Qed.

Lemma c05_update_nth : forall before after done j,
  Zlength before=Zlength after -> 0<=done<=Zlength before ->
  0<=j<Zlength before ->
  Znth j (c05_update_prefix before after done) 0=
    if j <? done then Znth j after 0 else Znth j before 0.
Proof.
  intros before after done j Hlen Hdone Hj;unfold c05_update_prefix.
  destruct (Z.ltb_spec j done).
  - rewrite app_Znth1 by (rewrite Zlength_sublist by lia;lia).
    apply Znth_sublist0;lia.
  - rewrite app_Znth2 by (rewrite Zlength_sublist by lia;lia).
    rewrite Zlength_sublist by lia.
    rewrite Znth_sublist by lia.
    f_equal;lia.
Qed.

Lemma c05_replace_length : forall (xs:list Z) n v,
  Zlength(replace_Znth n v xs)=Zlength xs.
Proof.
  intros xs n v;rewrite !Zlength_correct;f_equal;unfold replace_Znth.
  generalize (Z.to_nat n);clear n;induction xs as [|x xs IH];intros k;destruct k;cbn;auto.
Qed.

Lemma c05_update_next : forall before after done,
  Zlength before=Zlength after -> 0<=done<Zlength before ->
  replace_Znth done (Znth done after 0) (c05_update_prefix before after done)=
    c05_update_prefix before after (done+1).
Proof.
  intros before after done Hlen Hd;apply (proj2 (list_eq_ext _ _ 0));split.
  - rewrite c05_replace_length,!c05_update_length by lia;reflexivity.
  - intros j Hj;rewrite c05_replace_length,c05_update_length in Hj by lia.
    destruct (Z.eq_dec j done) as [E|E].
    + subst j;rewrite Znth_replace_Znth_Same by (rewrite c05_update_length by lia;lia).
      rewrite c05_update_nth by lia.
      assert (E:(done<?done+1)=true) by (apply Z.ltb_lt;lia);rewrite E;reflexivity.
    + rewrite Znth_replace_Znth_Diff by (try rewrite c05_update_length by lia;lia).
      rewrite !c05_update_nth by lia.
      destruct (Z.ltb_spec j done);destruct (Z.ltb_spec j (done+1));try lia;reflexivity.
Qed.
