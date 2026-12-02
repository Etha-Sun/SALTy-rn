(* [VEKTO-C-031], MSG-02r: common domain of defined A and B C calls.
   These are the flat-address consequences used by QCP. The same-object
   provenance premise is a C caller condition, not a theorem about QCP heaps.
   UINT64_MAX is also the representable one-past-address boundary (C-024).
   This replaces coverage of the old, extra modular-only address domain. *)
From Coq Require Import ZArith Lia.
From MaxPool Require Export InputDomain.
Local Open Scope Z_scope.

Definition mp_c031_add (base delta:Z) : Prop :=
  0<=base /\ 0<=delta /\ base+delta<=18446744073709551615.

Definition mp_c031_geometry (PT:MPPtrMap)
  (pixels K channels table offset stride inc output outinc:Z) : Prop :=
  (forall pixel, 0<=pixel<=pixels ->
    mp_c031_add table (inc*pixel) /\ mp_c031_add output (outinc*pixel)) /\
  (forall pixel row, 0<=pixel<pixels -> 0<=row<mp_pointer_count K ->
    mp_c031_add (mp_ptr_get PT (mp_table_at table inc pixel+8*row))
      (mp_offset_at offset stride pixel+4*channels)) /\
  (* A's post-increment after the final selected table read also forms
     the table cursor at max(1,K), although that cursor is not read. *)
  (forall pixel, 0<=pixel<pixels ->
    mp_c031_add (mp_table_at table inc pixel) (8*mp_pointer_count K)).

Lemma mp_c031_u64 : forall base delta,
  mp_c031_add base delta -> mp_u64(base+delta)=base+delta.
Proof.
  intros base delta H; unfold mp_c031_add in H.
  unfold mp_u64, unsigned_last_nbits.
  change ((base+delta) mod 18446744073709551616=base+delta).
  apply Z.mod_small; lia.
Qed.

Lemma mp_c031_delta_word : forall base delta,
  mp_c031_add base delta -> mp_word64 delta.
Proof. unfold mp_c031_add,mp_word64; intros; lia. Qed.

Lemma mp_c031_prefix : forall base delta small,
  mp_c031_add base delta -> 0<=small<=delta -> mp_c031_add base small.
Proof. unfold mp_c031_add; intros; lia. Qed.

Lemma mp_c031_zero_base : forall base delta,
  mp_c031_add base delta -> mp_c031_add 0 delta.
Proof. unfold mp_c031_add; intros; lia. Qed.

Lemma mp_c031_channel_address : forall base delta channel width,
  0<=delta -> 0<=channel<=width ->
  mp_c031_add base (delta+4*width) ->
  mp_u64(base+delta)+4*channel=base+mp_u64(delta+4*channel).
Proof.
  intros base delta channel width Hd Hc H.
  assert (Hfirst:mp_c031_add base delta) by
    (eapply mp_c031_prefix; [exact H|lia]).
  assert (Hchannel:mp_c031_add base (delta+4*channel)) by
    (eapply mp_c031_prefix; [exact H|lia]).
  rewrite (mp_c031_u64 base delta Hfirst).
  pose proof (mp_c031_u64 0 (delta+4*channel)
    (mp_c031_zero_base _ _ Hchannel)) as Hoffset.
  change (mp_u64(delta+4*channel)=delta+4*channel) in Hoffset.
  rewrite Hoffset.
  lia.
Qed.

Lemma mp_c031_outer_addresses : forall PT pixels K channels table offset stride inc output outinc pixel,
  mp_c031_geometry PT pixels K channels table offset stride inc output outinc ->
  0<=pixel<=pixels ->
  mp_table_at table inc pixel=table+inc*pixel /\
  mp_output_at output outinc pixel=output+outinc*pixel.
Proof.
  intros PT pixels K channels table offset stride inc output outinc pixel [H _] Hp.
  destruct (H pixel Hp) as [Ht Ho]; unfold mp_table_at,mp_output_at.
  split; apply mp_c031_u64; assumption.
Qed.
