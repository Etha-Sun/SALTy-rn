(* Checked resource adapters, not replacement intrinsic contracts.
   A single PWMap supports arbitrary read-only overlap of weights and bias. *)
From Coq Require Import ZArith List Lia.
From X32Packw Require Export ScalarMemory.
From X32Packw Require Import MainModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Lemma c17_nodup_is_redundant : forall F W G,
  pw_program_storage F W G -> pw_map_nodup F.
Proof.
  intros F W G H.
  unfold pw_program_storage, pw_call_inputs, pw_input_map_valid in H.
  repeat match goal with K : _ /\ _ |- _ => destruct K end.
  unfold pw_map_nodup.
  apply NoDup_map_inv with (f:=@fst Z Z). assumption.
Qed.

Definition c17_remove (F:PWMap) (p:Z) :=
  remove pw_pair_eq_dec (p,pw_get F p) F.

Lemma c17_input_member : forall F p n,
  pw_window F p n -> 0<n -> pw_present F p.
Proof.
  intros F p n Hw Hn.
  pose proof (pw_window_lane F p n 0 Hw ltac:(lia)) as H.
  replace (p+4*0) with p in H by lia. exact H.
Qed.

Lemma c17_remove_nodup : forall (F:PWMap) x,
  NoDup F -> NoDup (remove pw_pair_eq_dec x F).
Proof.
  induction F as [|a F IH]; intros x H; [constructor|].
  inversion H as [|a' F' Hnot Hnd]; subst a' F'.
  cbn [remove]. destruct (pw_pair_eq_dec x a).
  - apply IH; assumption.
  - constructor.
    + intro Hin. apply in_remove in Hin. tauto.
    + apply IH; assumption.
Qed.

Lemma c17_get_remove : forall F p v q, p<>q ->
  pw_get (remove pw_pair_eq_dec (p,v) F) q = pw_get F q.
Proof.
  induction F as [|[a x] F IH]; intros p v q H; [reflexivity|].
  cbn [remove]. destruct (pw_pair_eq_dec (p,v) (a,x)) as [E|E].
  - inversion E; subst a x. cbn [pw_get].
    destruct (Z.eqb_spec q p); [congruence|apply IH; assumption].
  - cbn [pw_get]. destruct (q =? a); [reflexivity|apply IH; assumption].
Qed.

Lemma c17_window_remove : forall F p n,
  pw_window F p (1+n) -> 0<=n ->
  pw_window (c17_remove F p) (p+4) n.
Proof.
  intros F p n [Hp [Hn Hw]] Hn0.
  split; [lia|]. split; [assumption|]. intros i Hi.
  unfold pw_present, c17_remove.
  rewrite c17_get_remove by lia.
  apply in_in_remove.
  - intro E. apply (f_equal (@fst Z Z)) in E.
    change (p+4+4*i=p) in E. lia.
  -
  specialize (Hw (1+i) ltac:(lia)).
  replace (p+4*(1+i)) with (p+4+4*i) in Hw by ring.
  exact Hw.
Qed.

Fixpoint c17_input_values_nat (n:nat) (F:PWMap) (p:Z) : list Z :=
  match n with
  | O => []
  | S k => pw_get F p :: c17_input_values_nat k (c17_remove F p) (p+4)
  end.
Fixpoint c17_input_rest_nat (n:nat) (F:PWMap) (p:Z) : PWMap :=
  match n with
  | O => F
  | S k => c17_input_rest_nat k (c17_remove F p) (p+4)
  end.
Definition c17_input_values (F:PWMap) (p n:Z) := c17_input_values_nat (Z.to_nat n) F p.
Definition c17_input_rest (F:PWMap) (p n:Z) :=
  pw_data (c17_input_rest_nat (Z.to_nat n) F p).

Lemma c17_uint_cons : forall (p n a:Z) (l:list Z),
  UIntArray.full p (1+n) (a::l) --||--
  p#UInt|->a ** UIntArray.full (p+4) n l.
Proof.
  intros. rewrite UIntArray.full_unfold.
  rewrite UIntArray.seg_0_shift.
  unfold UIntArray.full, UIntArray.seg, store_array.
  cbn [StoreUIntAsElement.storeA StoreUIntAsElement.sizeA].
  replace (p+1*sizeof(UINT)) with (p+4) by (rewrite sizeof_uint; lia).
  replace (1+n-1) with n by lia.
  replace (p+0*sizeof(UINT)) with p by lia.
  split; entailer!.
Qed.

Lemma c17_input_loan_nat : forall n F p,
  NoDup F -> pw_window F p (Z.of_nat n) ->
  pw_data F --||--
  UIntArray.full p (Z.of_nat n) (c17_input_values_nat n F p) **
  pw_data (c17_input_rest_nat n F p).
Proof.
  induction n as [|n IH]; intros F p Hnd Hw.
  - cbn [c17_input_values_nat c17_input_rest_nat].
    rewrite UIntArray.full_empty. split; entailer!.
  - rewrite Nat2Z.inj_succ in Hw |- *.
    replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in Hw |- * by lia.
    assert (Hp:pw_present F p).
    { destruct Hw as [_ [_ H]]. specialize (H 0 ltac:(lia)).
      replace (p+4*0) with p in H by lia. exact H. }
    pose proof (pw_data_pop F p Hnd Hp) as [Hout Hin].
    assert (Hnd2:NoDup (c17_remove F p)).
    { unfold c17_remove. apply c17_remove_nodup. exact Hnd. }
    pose proof (c17_window_remove F p (Z.of_nat n) Hw ltac:(lia)) as Hw2.
    specialize (IH (c17_remove F p) (p+4) Hnd2 Hw2).
    destruct IH as [IHout IHin].
    cbn [c17_input_values_nat c17_input_rest_nat].
    rewrite c17_uint_cons. split.
    + sep_apply Hout. unfold pw_data_rest. sep_apply IHout. entailer!.
    + sep_apply IHin. sep_apply Hin. entailer!.
Qed.

Theorem c17_input_loan : forall F p n,
  pw_map_nodup F -> pw_window F p n ->
  pw_data F --||-- UIntArray.full p n (c17_input_values F p n) ** c17_input_rest F p n.
Proof.
  intros F p n Hnd Hw. unfold c17_input_values, c17_input_rest.
  pose proof (c17_input_loan_nat (Z.to_nat n) F p Hnd) as H.
  destruct Hw as [Hp [Hn Hwin]].
  rewrite Z2Nat.id in H by lia. apply H. repeat split; assumption.
Qed.

Print Assumptions c17_input_loan.
