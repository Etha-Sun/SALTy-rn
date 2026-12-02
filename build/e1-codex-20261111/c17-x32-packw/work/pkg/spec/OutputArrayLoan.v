From Coq Require Import ZArith List Lia.
From C17Packw Require Export InputArrayLoan.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

(* An opaque pure capacity assertion avoids branching QCP's invariant state
   inventory on an implication. Native branch guards discharge its premise. *)
Definition c17_store_cap (W:list Z) (p active threshold width:Z) : Prop :=
  threshold<=active -> pw_write_window W p width.

Lemma c17_output_member : forall W p active threshold width,
  c17_store_cap W p active threshold width -> threshold<=active -> 0<width -> In p W.
Proof.
  intros W p active threshold width Hcap Hact Hwidth.
  destruct (Hcap Hact) as [_ [_ Hw]].
  specialize (Hw 0 ltac:(lia)). replace (p+4*0) with p in Hw by lia. exact Hw.
Qed.

Fixpoint c17_output_rest_nat (n:nat) (W:list Z) (p:Z) : list Z :=
  match n with O=>W | S k=>c17_output_rest_nat k (remove Z.eq_dec p W) (p+4) end.
Fixpoint c17_output_write_nat (n:nat) (p:Z) (L:list Z) (O:PWOutput) : PWOutput :=
  match n with
  | O=>O
  | S k=>pw_output_put (c17_output_write_nat k (p+4) (tl L) O) p (hd 0 L)
  end.
Definition c17_output_rest (W:list Z) (O:PWOutput) (p n:Z) :=
  pw_output (c17_output_rest_nat (Z.to_nat n) W p) O.
Definition c17_output_write (O:PWOutput) (p n:Z) (L:list Z) :=
  c17_output_write_nat (Z.to_nat n) p L O.

Lemma c17_write_window_prefix : forall W p m n,
  pw_write_window W p m -> 0<=n<=m -> pw_write_window W p n.
Proof.
  intros W p m n [Hp [Hm Hw]] Hn.
  split; [assumption|]. split; [lia|]. intros i Hi. apply Hw. lia.
Qed.

Lemma c17_out_remove_nodup : forall W p, NoDup W -> NoDup (remove Z.eq_dec p W).
Proof.
  induction W as [|a W IH]; intros p H; [constructor|].
  inversion H as [|a' W' Hnot Hnd]; subst a' W'.
  cbn [remove]. destruct (Z.eq_dec p a).
  - apply IH; assumption.
  - constructor; [intro Hin; apply in_remove in Hin; tauto|apply IH; assumption].
Qed.

Lemma c17_write_window_remove : forall W p n,
  pw_write_window W p (1+n) -> 0<=n ->
  pw_write_window (remove Z.eq_dec p W) (p+4) n.
Proof.
  intros W p n [Hp [Hn Hw]] Hn0.
  split; [lia|]. split; [assumption|]. intros i Hi.
  apply in_in_remove; [lia|].
  specialize (Hw (1+i) ltac:(lia)).
  replace (p+4*(1+i)) with (p+4+4*i) in Hw by ring. exact Hw.
Qed.

Lemma c17_uint_undef_cons : forall (p n:Z), 0<=n ->
  UIntArray.undef_full p (1+n) --||--
  p#UInt|->_ ** UIntArray.undef_full (p+4) n.
Proof.
  intros p n Hn.
  replace (1+n) with (n+1) by lia.
  rewrite (UIntArray.undef_full_unfold p n nil) by lia.
  rewrite UIntArray.undef_seg_0_shift.
  unfold UIntArray.undef_full, UIntArray.undef_seg, store_undef_array.
  cbn [StoreUIntAsElement.undefstoreA StoreUIntAsElement.sizeA].
  replace (p+1*sizeof(UINT)) with (p+4) by (rewrite sizeof_uint; lia).
  replace (n+1-1) with n by lia.
  replace (p+0*sizeof(UINT)) with p by lia.
  rewrite Z.sub_0_r.
  split; entailer!.
Qed.

Lemma c17_output_loan_nat : forall n W O p,
  NoDup W -> pw_write_window W p (Z.of_nat n) ->
  pw_output W O |-- UIntArray.undef_full p (Z.of_nat n) **
    pw_output (c17_output_rest_nat n W p) O.
Proof.
  induction n as [|n IH]; intros W O p Hnd Hw.
  - cbn [c17_output_rest_nat]. rewrite UIntArray.undef_full_empty. entailer!.
  - rewrite Nat2Z.inj_succ in Hw |- *.
    replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in Hw |- * by lia.
    assert (Hp:In p W).
    { destruct Hw as [_ [_ H]]. specialize (H 0 ltac:(lia)).
      replace (p+4*0) with p in H by lia. exact H. }
    pose proof (proj1(pw_output_loan W O p Hnd Hp)) as Hout.
    pose proof (c17_out_remove_nodup W p Hnd) as Hnd2.
    pose proof (c17_write_window_remove W p (Z.of_nat n) Hw ltac:(lia)) as Hw2.
    specialize (IH (remove Z.eq_dec p W) O (p+4) Hnd2 Hw2).
    cbn [c17_output_rest_nat]. rewrite c17_uint_undef_cons by lia.
    sep_apply Hout. unfold pw_output_rest.
    sep_apply pw_output_forget_cell. sep_apply IH. entailer!.
Qed.

Lemma c17_output_return_nat : forall n W O p L,
  NoDup W -> pw_write_window W p (Z.of_nat n) ->
  UIntArray.full p (Z.of_nat n) L **
  pw_output (c17_output_rest_nat n W p) O |--
  pw_output W (c17_output_write_nat n p L O).
Proof.
  induction n as [|n IH]; intros W O p L Hnd Hw.
  - cbn [c17_output_rest_nat c17_output_write_nat].
    prop_apply UIntArray.full_Zlength. Intros.
    assert (L=[]) by (apply Zlength_nil_inv; lia). subst L.
    rewrite UIntArray.full_empty. entailer!.
  - rewrite Nat2Z.inj_succ in Hw |- *.
    replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in Hw |- * by lia.
    destruct L as [|a L].
    + prop_apply UIntArray.full_Zlength. Intros.
      rewrite Zlength_nil in *. entailer!; lia.
    + cbn [c17_output_rest_nat c17_output_write_nat hd tl].
      rewrite c17_uint_cons.
      assert (Hp:In p W).
      { destruct Hw as [_ [_ H]]. specialize (H 0 ltac:(lia)).
        replace (p+4*0) with p in H by lia. exact H. }
      pose proof (c17_out_remove_nodup W p Hnd) as Hnd2.
      pose proof (c17_write_window_remove W p (Z.of_nat n) Hw ltac:(lia)) as Hw2.
      specialize (IH (remove Z.eq_dec p W) O (p+4) L Hnd2 Hw2).
      sep_apply IH.
      sep_apply (pw_output_writeback W (c17_output_write_nat n (p+4) L O) p a Hnd Hp).
      entailer!.
Qed.

Theorem c17_output_loan : forall W O p n,
  NoDup W -> pw_write_window W p n ->
  pw_output W O |-- UIntArray.undef_full p n ** c17_output_rest W O p n.
Proof.
  intros W O p n Hnd Hw. unfold c17_output_rest.
  pose proof (c17_output_loan_nat (Z.to_nat n) W O p Hnd) as H.
  destruct Hw as [Hp [Hn Hwin]]. rewrite Z2Nat.id in H by lia.
  apply H. repeat split; assumption.
Qed.
Theorem c17_output_return : forall W O p n L,
  NoDup W -> pw_write_window W p n ->
  UIntArray.full p n L ** c17_output_rest W O p n |--
  pw_output W (c17_output_write O p n L).
Proof.
  intros W O p n L Hnd Hw. unfold c17_output_rest, c17_output_write.
  pose proof (c17_output_return_nat (Z.to_nat n) W O p L Hnd) as H.
  destruct Hw as [Hp [Hn Hwin]]. rewrite Z2Nat.id in H by lia.
  apply H. repeat split; assumption.
Qed.

Print Assumptions c17_output_loan.
Print Assumptions c17_output_return.
