Lemma kdr : forall b, 0 <= b -> Z.rem b 4 = 0 -> b = 4 * (b / 4).
Proof. intros b Hb H. rewrite Z.rem_mod_nonneg in H by lia. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.
Lemma kdm : forall b, b mod 4 = 0 -> b = 4 * (b / 4).
Proof. intros b H. pose proof (Z.div_mod b 4 ltac:(lia)). lia. Qed.
Ltac ksh := repeat rewrite Z.shiftr_div_pow2 in * by lia; try (change (2 ^ 2) with 4 in *); repeat (match goal with H : ?b mod 4 = 0 |- _ => let H' := fresh "Hdm" in pose proof (kdm b H) as H'; clear H | H : Z.rem ?b 4 = 0 |- _ => let H' := fresh "Hdm" in pose proof (kdr b ltac:(lia) H) as H'; clear H end).
Ltac ksub := repeat match goal with H : ?v = Z.shiftr _ 2 |- _ => is_var v; subst v end.

Lemma land2_ne : forall x, 0 <= x < 4 -> Z.land x 2 <> 0 -> x = 2 \/ x = 3.
Proof. intros x H. assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3) as Hc by lia. destruct Hc as [H0|[H0|[H0|H0]]]; subst; simpl; intros; first [lia | contradiction]. Qed.
Lemma land2_eq : forall x, 0 <= x < 4 -> Z.land x 2 = 0 -> x = 0 \/ x = 1.
Proof. intros x H. assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3) as Hc by lia. destruct Hc as [H0|[H0|[H0|H0]]]; subst; simpl; intros; first [lia | discriminate]. Qed.
Lemma land1_ne : forall x, 0 <= x < 4 -> Z.land x 1 <> 0 -> x = 1 \/ x = 3.
Proof. intros x H. assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3) as Hc by lia. destruct Hc as [H0|[H0|[H0|H0]]]; subst; simpl; intros; first [lia | contradiction]. Qed.
Lemma land1_eq : forall x, 0 <= x < 4 -> Z.land x 1 = 0 -> x = 0 \/ x = 2.
Proof. intros x H. assert (x = 0 \/ x = 1 \/ x = 2 \/ x = 3) as Hc by lia. destruct Hc as [H0|[H0|[H0|H0]]]; subst; simpl; intros; first [lia | discriminate]. Qed.
Ltac kland := repeat match goal with
  | H : Z.land ?x 2 <> 0 |- _ => let H' := fresh "Hl" in pose proof (land2_ne x ltac:(lia) H) as H'; destruct H' as [H'|H']; subst x
  | H : Z.land ?x 2 = 0 |- _ => let H' := fresh "Hl" in pose proof (land2_eq x ltac:(lia) H) as H'; destruct H' as [H'|H']; subst x
  | H : Z.land ?x 1 <> 0 |- _ => let H' := fresh "Hl" in pose proof (land1_ne x ltac:(lia) H) as H'; destruct H' as [H'|H']; subst x
  | H : Z.land ?x 1 = 0 |- _ => let H' := fresh "Hl" in pose proof (land1_eq x ltac:(lia) H) as H'; destruct H' as [H'|H']; subst x
  end.
Ltac kred := try (cbv [Z.land Pos.land] in *).
Ltac kdiv1 e :=
  let H1 := fresh "Hdv" in let H2 := fresh "Hbd" in let q := fresh "q" in let r := fresh "r" in let E1 := fresh "E" in let E2 := fresh "E" in
  pose proof (Z.div_mod e 4 ltac:(lia)) as H1; pose proof (Z.mod_pos_bound e 4 ltac:(lia)) as H2;
  remember (Z.div e 4) as q eqn:E1 in *; remember (Z.modulo e 4) as r eqn:E2 in *; clear E1 E2.
Ltac kdiv := repeat match goal with
  | |- context[Z.div ?e 4] => kdiv1 e
  | H : context[Z.div ?e 4] |- _ => kdiv1 e
  end.
Ltac kundef := repeat match goal with
  | |- ?L |-- ?R =>
      match L with context[store_uint ?p ?v] =>
        match R with context[undef_store_uint ?p] => sep_apply (store_uint_undef_store_uint p v) end end
  | |- ?L |-- ?R =>
      match L with context[store_uint64 ?p ?v] =>
        match R with context[undef_store_uint64 ?p] => sep_apply (store_uint64_undef_store_uint64 p v) end end
  end.
