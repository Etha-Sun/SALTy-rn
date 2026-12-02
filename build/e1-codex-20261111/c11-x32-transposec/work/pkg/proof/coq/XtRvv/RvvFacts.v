From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
From AUXLib Require Import ListLib.
From XtRvv Require Import NeonModel Memory GridPhase RvvState.
Local Open Scope Z_scope.

Lemma xt_rpart_length : forall I old w h si so r vl c,
 Zlength (xt_rpart I old w h si so r vl c) = Zlength old.
Proof. intros. unfold xt_rpart. apply xt_mgen_length. apply Zlength_nonneg. Qed.

Lemma xt_rpart_no_columns : forall I old w h si so r vl,
 1<=w -> 1<=h -> (w=1 \/ 4*h<=so) -> Zlength old=xt_nout w h so ->
 xt_rpart I old w h si so r vl 0 = xt_rpart I old w h si so r 0 0.
Proof.
 intros I old w h si so r vl Hw Hh Hos Hlen.
 apply xt_opt_ext;[rewrite !xt_rpart_length;reflexivity|].
 rewrite xt_rpart_length. intros k Hk.
 pose proof (xt_grid_coords w h so k Hw Hh Hos ltac:(lia)) as [Hj _].
 unfold xt_rpart. rewrite !xt_mgen_nth by assumption.
 cbv zeta. fold (xt_grid_col w so k) (xt_grid_row w so k).
 assert (E : (xt_grid_col w so k <? 0)=false) by (apply Z.ltb_ge;lia).
 rewrite E,!Bool.andb_false_r. reflexivity.
Qed.

Lemma xt_rpart_zero : forall I old w h si so,
 1<=w -> 1<=h -> (w=1 \/ 4*h<=so) -> Zlength old=xt_nout w h so ->
 xt_rpart I old w h si so 0 0 0=old.
Proof.
 intros I old w h si so Hw Hh Hos Hlen.
 apply xt_opt_ext;[rewrite xt_rpart_length;reflexivity|].
 rewrite xt_rpart_length. intros k Hk.
 pose proof (xt_grid_coords w h so k Hw Hh Hos ltac:(lia)) as [Hj [Hi _]].
 unfold xt_rpart. rewrite xt_mgen_nth by assumption.
 cbv zeta. fold (xt_grid_col w so k) (xt_grid_row w so k).
 xt_zb;reflexivity.
Qed.

Lemma xt_rpart_advance : forall I old w h si so r vl,
 0<=r -> 0<=vl -> xt_rpart I old w h si so r vl w =
 xt_rpart I old w h si so (r+vl) 0 0.
Proof.
 intros. unfold xt_rpart. f_equal. apply functional_extensionality. intros k.
 cbv zeta. xt_zb;reflexivity.
Qed.

Lemma xt_rpart_finished : forall I old w h si so,
 xt_rpart I old w h si so h 0 0=xt_result I old w h si so.
Proof.
 intros. unfold xt_rpart,xt_result,xt_mpart.
 f_equal. apply functional_extensionality. intros k.
 cbv zeta. xt_zb;reflexivity.
Qed.

Lemma xt_rpart_store : forall I old w h si so r vl c D V,
 1<=w -> 1<=h -> (w=1 \/ 4*h<=so) -> Zlength old=xt_nout w h so ->
 0<=r -> 1<=vl -> r+vl<=h -> 0<=c<w ->
 D=c*(so/4)+r -> Zlength V=vl ->
 (forall j,0<=j<vl -> Znth j V 0=xt_grid_value I si c (r+j)) ->
 xt_mput (xt_rpart I old w h si so r vl c) D V =
 xt_rpart I old w h si so r vl (c+1).
Proof.
 intros I old w h si so r vl c D V Hw Hh Hos Hlen Hr Hvl Hcap Hc HD HV HVn.
 apply xt_opt_ext;[rewrite xt_mput_length,!xt_rpart_length;reflexivity|].
 rewrite xt_mput_length,xt_rpart_length. intros k Hk.
 rewrite xt_grid_put_read by (rewrite xt_rpart_length;lia). rewrite HV.
 unfold xt_rpart. rewrite !xt_mgen_nth by assumption.
 pose proof(xt_grid_coords w h so k Hw Hh Hos ltac:(lia)) as (Hj & Hi & Hki & H1 & H2).
 set(j:=xt_grid_col w so k) in *;set(i:=xt_grid_row w so k) in *.
 change ((if (D<=?k)&&(k<?D+vl) then Some(Znth (k-D) V 0)
 else if (j<?w)&&(i<?h)&&((i<?r)||((i<?r+vl)&&(j<?c)))
 then Some(xt_grid_value I si j i) else Znth k old None)
 = (if (j<?w)&&(i<?h)&&((i<?r)||((i<?r+vl)&&(j<?c+1)))
 then Some(xt_grid_value I si j i) else Znth k old None)).
 assert(Hwindow:((D<=?k)&&(k<?D+vl))=((j=?c)&&(r<=?i)&&(i<?r+vl))).
 { destruct(Z.eq_dec w 1) as [E|E].
   - destruct(H1 E) as [Ej Ei]. assert(Ec:c=0) by lia.
     rewrite Ej,Ei,Ec in *. subst D. cbn. f_equal;lia.
   - replace (j=?c) with (j=?c+0) by (f_equal;lia).
     assert(Hso:h<=so/4) by (apply Z.div_le_lower_bound;destruct Hos;lia).
     specialize(H2 E).
     apply (xt_grid_window (so/4) k j i D c r vl 0);lia. }
 rewrite Hwindow.
 clearbody j i.
 xt_zb.
 all: try rewrite HVn by lia.
 all: try subst j.
 all: unfold xt_grid_value;try reflexivity;f_equal;f_equal;nia.
Qed.

Print Assumptions xt_rpart_store.
Print Assumptions xt_rpart_finished.
