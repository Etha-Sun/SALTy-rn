Lemma quot_pos_multiple : forall b,0<b -> Z.rem b 4=0 -> 0<Z.quot b 4.
Proof. intros. rewrite Z.rem_mod_nonneg in H0 by lia. rewrite Z.quot_div_nonneg by lia. pose proof (Z.div_mod b 4 ltac:(lia));nia. Qed.
Ltac ptr_arith := repeat match goal with H:?p = ?base + ?off * 4 |- _ => is_var p;subst p end;
 repeat match goal with |- context[?a+?b-?a] => replace (a+b-a) with b by ring end;
 rewrite ?Z.quot_mul,?Z.rem_mul,?Z.mod_mul by lia.

