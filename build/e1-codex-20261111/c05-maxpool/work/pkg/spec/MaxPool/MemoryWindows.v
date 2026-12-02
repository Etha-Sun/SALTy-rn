From Coq Require Import ZArith List Lia Bool.
From MaxPool Require Import ReadCell.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Fixpoint mp_values_n (F:MPFloatMap) (p:Z) (n:nat) : list fp32 :=
  match n with O=>[] | S k=>mp_get F p::mp_values_n F (p+4) k end.
Fixpoint mp_fpop_window (F:MPFloatMap) (p:Z) (n:nat) : MPFloatMap :=
  match n with O=>F | S k=>mp_fpop_window (mp_fpop F p) (p+4) k end.
Fixpoint mp_float_cells (p:Z) (L:list fp32) : Assertion :=
  match L with []=>emp | v::rest=>(p # Float |-> v)**mp_float_cells (p+4) rest end.

Lemma mp_get_pop_other : forall F p q, p<>q -> mp_get (mp_fpop F p) q=mp_get F q.
Proof.
  induction F as [|[r v]F IH]; intros p q Hpq; [reflexivity|].
  cbn [mp_fpop mp_get]; destruct (Z.eqb_spec p r); subst.
  - cbn [mp_get]. destruct (Z.eqb_spec q r); [congruence|reflexivity].
  - cbn [mp_get]. destruct (Z.eqb_spec q r); [reflexivity|apply IH; exact Hpq].
Qed.

Lemma mp_float_cons_full : forall p L v,
  FloatArray.full p (Zlength (v::L)) (v::L) --||--
  (p # Float |-> v)**FloatArray.full (p+4) (Zlength L) L.
Proof.
  intros p L v; rewrite FloatArray.full_unfold, FloatArray.seg_0_shift.
  rewrite Zlength_cons.
  unfold StoreFloatAsElement.sizeA; change (sizeof(FLOAT)) with 4.
  replace (p+1*4) with (p+4) by lia.
  replace (Zlength L+1-1) with (Zlength L) by lia.
  unfold FloatArray.seg,FloatArray.full,store_array,StoreFloatAsElement.storeA.
  replace (Z.succ (Zlength L)-1) with (Zlength L) by lia.
  replace (p+0*4) with p by lia.
  split; csimpl; entailer!.
Qed.

Lemma mp_float_cells_full : forall L p,
  mp_float_cells p L --||-- FloatArray.full p (Zlength L) L.
Proof.
  intros xs; induction xs as [|v xs IH]; intros p.
  - cbn [mp_float_cells]; unfold FloatArray.full,store_array; cbn; split; entailer!.
  - cbn [mp_float_cells]; rewrite (IH (p+4)),mp_float_cons_full; split; entailer!.
Qed.

Lemma mp_values_n_length : forall n F p,
  Zlength (mp_values_n F p n)=Z.of_nat n.
Proof.
  induction n; intros F p; [reflexivity|].
  cbn [mp_values_n]; rewrite Zlength_cons,IHn,Nat2Z.inj_succ; lia.
Qed.

Lemma mp_fpop_preserves_entry : forall F p q v,
  p<>q -> In (q,v) F -> In (q,v) (mp_fpop F p).
Proof.
  induction F as [|[r w]F IH]; intros p q v Hpq Hq; [contradiction|].
  cbn [mp_fpop]. destruct (Z.eqb_spec p r); subst.
  - destruct Hq as [E|Hq]; [inversion E; congruence|exact Hq].
  - cbn. destruct Hq as [E|Hq]; [left;exact E|right;apply IH;assumption].
Qed.

Lemma mp_present_pop_other : forall F p q,
  p<>q -> mp_present F q -> mp_present (mp_fpop F p) q.
Proof.
  intros F p q Hpq Hq; unfold mp_present in *.
  rewrite mp_get_pop_other by exact Hpq.
  apply mp_fpop_preserves_entry; assumption.
Qed.

Lemma mp_values_pop_before : forall n F p q, p<q ->
  mp_values_n (mp_fpop F p) q n=mp_values_n F q n.
Proof.
  induction n; intros F p q Hpq; [reflexivity|].
  cbn [mp_values_n]; rewrite mp_get_pop_other by lia; f_equal; apply IHn; lia.
Qed.

Lemma mp_window_pop_head : forall F p n,
  mp_window F p (Z.of_nat (S n)) ->
  mp_window (mp_fpop F p) (p+4) (Z.of_nat n).
Proof.
  intros F p n [Hp [Hn Hcells]]; unfold mp_window; split; [lia|].
  split; [lia|]. intros j Hj.
  apply mp_present_pop_other; [lia|].
  replace (p+4+4*j) with (p+4*(j+1)) by lia.
  apply Hcells; rewrite Nat2Z.inj_succ; lia.
Qed.

Lemma mp_data_window_cells : forall n F p,
  mp_window F p (Z.of_nat n) ->
  mp_data F --||--
    mp_float_cells p (mp_values_n F p n)**mp_data (mp_fpop_window F p n).
Proof.
  induction n as [|n IH]; intros F p Hwin.
  - cbn [mp_values_n mp_float_cells mp_fpop_window]; split; entailer!.
  - assert (Hp:mp_present F p).
    { destruct Hwin as [_ [_ Hcells]]. replace p with (p+4*0) by lia.
      apply Hcells; lia. }
    destruct (mp_data_pop F p Hp) as [Hfirst Hback].
    destruct (IH (mp_fpop F p) (p+4) (mp_window_pop_head F p n Hwin)) as [Htail Htailback].
    cbn [mp_values_n mp_float_cells mp_fpop_window].
    rewrite <-(mp_values_pop_before n F p (p+4)) by lia.
    split.
    + sep_apply Hfirst; sep_apply Htail; entailer!.
    + sep_apply Htailback; sep_apply Hback; entailer!.
Qed.

Lemma mp_data_window_array : forall n F p,
  mp_window F p (Z.of_nat n) ->
  mp_data F --||-- FloatArray.full p (Z.of_nat n) (mp_values_n F p n) **
    mp_data (mp_fpop_window F p n).
Proof.
  intros n F p Hwin; rewrite (mp_data_window_cells n F p Hwin),
    mp_float_cells_full,mp_values_n_length; split; entailer!.
Qed.

Lemma mp_values_n_nth : forall n F p j d,
  (j<n)%nat -> nth j (mp_values_n F p n) d=mp_get F (p+4*Z.of_nat j).
Proof.
  intros n;induction n as [|n IH];intros F p j d Hj;[lia|].
  destruct j as [|j];cbn [mp_values_n List.nth].
  - rewrite ?Z.mul_0_r,?Z.add_0_r;reflexivity.
  - rewrite IH by lia;rewrite Nat2Z.inj_succ.
    replace (p+4+4*Z.of_nat j) with (p+4*Z.succ(Z.of_nat j)) by lia;reflexivity.
Qed.

Lemma mp_values_n_Znth : forall n F p j d,
  0<=j<Z.of_nat n -> Znth j (mp_values_n F p n) d=mp_get F (p+4*j).
Proof.
  intros n F p j d Hj;unfold Znth.
  assert (Hjn:(Z.to_nat j<n)%nat).
  { apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia. }
  rewrite mp_values_n_nth by exact Hjn;rewrite Z2Nat.id by lia;reflexivity.
Qed.
