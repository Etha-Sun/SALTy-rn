From Coq Require Import ZArith Lia.
From XtRvv Require Import NeonModel.
Local Open Scope Z_scope.
Lemma xt_doz2_column_step : forall W w,
  0<w ->
  2*((W+1)/2-(xt_doz w 2+1)/2)=2*((W+1)/2-(w+1)/2)+2.
Proof.
  intros W w Hw. unfold xt_doz. destruct (Z.ltb_spec 2 w).
  - replace(w-2+1) with (w+1+(-1)*2) by ring.
    rewrite Z.div_add by lia. ring.
  - destruct(Z.eq_dec w 1) as [E|E].
    + subst w. change (2*((W+1)/2-0)=2*((W+1)/2-1)+2). ring.
    + assert(w=2) by lia. subst w.
      change (2*((W+1)/2-0)=2*((W+1)/2-1)+2). ring.
Qed.
Print Assumptions xt_doz2_column_step.

Lemma xt_nonfirst_width : forall W w,
  0<w -> 1<=(W+1)/2-(w+1)/2 -> 2<=W.
Proof.
  intros W w Hw Hcols.
  pose proof(Z.div_mod (W+1) 2 ltac:(lia)).
  pose proof(Z.mod_pos_bound (W+1) 2 ltac:(lia)).
  pose proof(Z.div_mod (w+1) 2 ltac:(lia)).
  pose proof(Z.mod_pos_bound (w+1) 2 ltac:(lia)). lia.
Qed.
Print Assumptions xt_nonfirst_width.

Lemma xt_columns_nonneg : forall W w,w<=W -> 0<=2*((W+1)/2-(w+1)/2).
Proof. intros. pose proof(Z.div_le_mono (w+1) (W+1) 2 ltac:(lia) ltac:(lia)). lia. Qed.
Print Assumptions xt_columns_nonneg.

Lemma xt_doz2_product : forall W w c,
  w=W-c -> xt_doz w 2*(W-xt_doz w 2-(c+2))=0.
Proof.
  intros W w c Hcol. unfold xt_doz. destruct(Z.ltb_spec 2 w).
  - replace(W-(w-2)-(c+2)) with 0 by lia. ring.
  - ring.
Qed.
Print Assumptions xt_doz2_product.
