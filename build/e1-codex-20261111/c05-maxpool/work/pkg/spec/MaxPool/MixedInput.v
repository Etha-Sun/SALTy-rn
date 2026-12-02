(* Development of an exact borrowed mixed input view for the NEON tail.
   Some cells retain their original bits; None cells stay uninitialized.
   This draft is not part of the package gate until explicitly integrated. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import InputDomain ReadCell MemoryWindows OutputWindows OutputFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Definition mp_input_buffer F U : Assertion := mp_data F**mp_uninit U.
Definition mp_input_u_head F U p : list Z :=
  match mp_lookup F p with Some _=>U | None=>mp_addr_pop U p end.
Fixpoint mp_input_upop F U p (n:nat) : list Z :=
  match n with O=>U | S k=>mp_input_upop (mp_fpop F p) (mp_input_u_head F U p) (p+4) k end.
Definition mp_mixed_window F U p (n:Z) : Prop :=
  forall j,0<=j<n -> mp_readable_cell F U (p+4*j).

Lemma mp_lookup_some_entry : forall F p v,
  mp_lookup F p=Some v -> In (p,v) F.
Proof.
  induction F as [|[q x]F IH];intros p v H;[discriminate|].
  cbn [mp_lookup] in H;destruct (Z.eqb_spec p q);subst.
  - inversion H;subst;left;reflexivity.
  - right;apply IH;exact H.
Qed.

Lemma mp_lookup_some_present : forall F p v,
  mp_lookup F p=Some v ->mp_present F p.
Proof.
  intros F p v H;unfold mp_present;rewrite mp_lookup_some with (v:=v) by exact H.
  apply mp_lookup_some_entry;exact H.
Qed.

Lemma mp_lookup_none_no_entry : forall F p,
  mp_lookup F p=None ->forall v,~In (p,v) F.
Proof.
  induction F as [|[q x]F IH];intros p H v Hin;[contradiction|].
  cbn [mp_lookup] in H;destruct (Z.eqb_spec p q);[discriminate|].
  destruct Hin as [E|Hin];[inversion E;congruence|apply(IH p H v);exact Hin].
Qed.

Lemma mp_lookup_none_not_present : forall F p,
  mp_lookup F p=None ->~mp_present F p.
Proof. intros F p H Hp;apply (mp_lookup_none_no_entry F p H (mp_get F p));exact Hp. Qed.

Lemma mp_fpop_none : forall F p,
  mp_lookup F p=None ->mp_fpop F p=F.
Proof.
  induction F as [|[q v]F IH];intros p H;[reflexivity|].
  cbn [mp_lookup] in H;cbn [mp_fpop];destruct (Z.eqb p q);[discriminate|].
  f_equal;apply IH;exact H.
Qed.

Lemma mp_lookup_pop_other : forall F p q,
  p<>q ->mp_lookup(mp_fpop F p)q=mp_lookup F q.
Proof.
  induction F as [|[r v]F IH];intros p q Hpq;[reflexivity|].
  cbn [mp_fpop mp_lookup];destruct(Z.eqb_spec p r);subst.
  - cbn [mp_lookup];destruct(Z.eqb_spec q r);[congruence|reflexivity].
  - cbn [mp_lookup];destruct(Z.eqb_spec q r);[reflexivity|apply IH;exact Hpq].
Qed.

Lemma mp_input_cells_pop_before : forall n F p q,
  p<q ->mp_input_cells(mp_fpop F p)q n=mp_input_cells F q n.
Proof.
  induction n;intros F p q Hpq;[reflexivity|].
  cbn [mp_input_cells];rewrite mp_lookup_pop_other by lia;f_equal;apply IHn;lia.
Qed.

Lemma mp_uninit_out : forall U,
  mp_uninit U=mp_out U (fun _=>None).
Proof.
  intro U;induction U;[reflexivity|];cbn [mp_uninit mp_out mp_out_cell];rewrite IHU;reflexivity.
Qed.

Lemma mp_uninit_pop : forall U p,In p U ->
  mp_uninit U --||--(p # Float |->_)**mp_uninit(mp_addr_pop U p).
Proof.
  intros U p Hp;rewrite !mp_uninit_out;apply(mp_out_pop U (fun _=>None) p Hp).
Qed.

Lemma mp_input_buffer_head : forall F U p,
  mp_readable_cell F U p ->
  mp_input_buffer F U --||--
    mp_option_cell p (mp_lookup F p)**mp_input_buffer(mp_fpop F p)(mp_input_u_head F U p).
Proof.
  intros F U p Hread;unfold mp_input_buffer,mp_input_u_head.
  destruct(mp_lookup F p)as[v|]eqn:E.
  - pose proof(mp_lookup_some_present F p v E)as Hp.
    rewrite(mp_data_pop F p Hp), (mp_lookup_some F p v E).
    unfold mp_option_cell;split;entailer!.
  - assert(Hp:In p U).
    { destruct Hread as[Hread|Hread];[exfalso;apply(mp_lookup_none_not_present F p E);exact Hread|exact Hread]. }
    rewrite(mp_fpop_none F p E),(mp_uninit_pop U p Hp).
    unfold mp_option_cell;split;entailer!.
Qed.

Lemma mp_readable_pop : forall F U p q,
  p<>q ->mp_readable_cell F U q ->
  mp_readable_cell(mp_fpop F p)(mp_input_u_head F U p)q.
Proof.
  intros F U p q Hpq Hread;unfold mp_input_u_head.
  destruct(mp_lookup F p);destruct Hread as[HF|HU].
  - left;apply mp_present_pop_other;assumption.
  - right;exact HU.
  - left;apply mp_present_pop_other;assumption.
  - right;apply mp_addr_pop_preserves_other;assumption.
Qed.

Lemma mp_mixed_window_pop_head : forall F U p n,
  mp_mixed_window F U p (Z.of_nat(S n)) ->
  mp_mixed_window(mp_fpop F p)(mp_input_u_head F U p)(p+4)(Z.of_nat n).
Proof.
  intros F U p n H j Hj;apply mp_readable_pop;[lia|].
  replace(p+4+4*j)with(p+4*(j+1))by lia;apply H;rewrite Nat2Z.inj_succ;lia.
Qed.

Lemma mp_input_buffer_window_cells : forall n F U p,
  mp_mixed_window F U p (Z.of_nat n) ->
  mp_input_buffer F U --||--
    mp_option_cells p (mp_input_cells F p n)**
    mp_input_buffer(mp_fpop_window F p n)(mp_input_upop F U p n).
Proof.
  induction n as[|n IH];intros F U p Hwin.
  - cbn [mp_input_cells mp_fpop_window mp_input_upop mp_option_cells];split;entailer!.
  - assert(Hp:mp_readable_cell F U p).
    { replace p with(p+4*0)by lia;apply Hwin;lia. }
    rewrite(mp_input_buffer_head F U p Hp).
    rewrite(IH (mp_fpop F p)(mp_input_u_head F U p)(p+4)
      (mp_mixed_window_pop_head F U p n Hwin)).
    cbn [mp_input_cells mp_option_cells mp_fpop_window mp_input_upop].
    rewrite mp_input_cells_pop_before by lia;split;entailer!.
Qed.

Lemma mp_input_cells_length : forall n F p,
  Zlength(mp_input_cells F p n)=Z.of_nat n.
Proof.
  induction n;intros F p;[reflexivity|].
  cbn[mp_input_cells];rewrite Zlength_cons,IHn,Nat2Z.inj_succ;lia.
Qed.

Lemma mp_input_buffer_window_array : forall n F U p,
  mp_mixed_window F U p (Z.of_nat n) ->
  mp_input_buffer F U --||--
    FloatArray.mixed_full p (Z.of_nat n)(mp_input_cells F p n)**
    mp_input_buffer(mp_fpop_window F p n)(mp_input_upop F U p n).
Proof.
  intros n F U p H;rewrite (mp_input_buffer_window_cells n F U p H).
  rewrite mp_option_cells_mixed,mp_input_cells_length;split;entailer!.
Qed.
