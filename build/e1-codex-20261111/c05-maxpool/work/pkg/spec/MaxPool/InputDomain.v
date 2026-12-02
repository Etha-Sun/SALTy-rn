(* Read-only aliases and possibly-unwritten padding are represented once.
   This expands the reusable old all-defined footprint; it does not introduce
   an initialization restriction on input padding or on the output map. *)
From Coq Require Import ZArith List Lia Bool.
From MaxPool Require Export ContractModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Fixpoint mp_uninit (U:list Z) : Assertion :=
  match U with [] => emp | p::rest => (p # Float |->_) ** mp_uninit rest end.
Definition mp_input_mem (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) : Assertion :=
  mp_data F ** mp_uninit U ** mp_ptr_data PT.
Definition mp_readable_cell (F:MPFloatMap) (U:list Z) (p:Z) : Prop :=
  mp_present F p \/ In p U.

Fixpoint mp_lookup (F:MPFloatMap) (p:Z) : option fp32 :=
  match F with [] => None | (q,v)::rest => if Z.eqb p q then Some v else mp_lookup rest p end.
Fixpoint mp_input_cells (F:MPFloatMap) (p:Z) (n:nat) : list (option fp32) :=
  match n with O => [] | S k => mp_lookup F p :: mp_input_cells F (p+4) k end.

Definition mp_pixel_readable_any (F:MPFloatMap) (U:list Z) (PT:MPPtrMap)
  (table offset K channels:Z) : Prop :=
  mp_ptr_window PT table (mp_pointer_count K) /\
  forall i, 0<=i<mp_pointer_count K ->
  let row := mp_u64 (mp_ptr_get PT (table+8*i)+offset) in
  mp_window F row channels /\
  forall j, channels<=j<channels+3 -> mp_readable_cell F U (row+4*j).

Definition mp_geometry_any (F:MPFloatMap) (U:list Z) (PT:MPPtrMap) (W:list Z)
  (pixels K channels table offset stride inc output outinc:Z) : Prop :=
  NoDup W /\ forall pixel, 0<=pixel<pixels ->
  mp_pixel_readable_any F U PT (mp_table_at table inc pixel)
    (mp_offset_at offset stride pixel) K channels /\
  mp_write_window W (mp_output_at output outinc pixel) (channels+3).

(* Parameter cells may alias read-only row cells. They are entries in F,
   rather than additional separated copies of the same float resources. *)
Definition mp_params_present (F:MPFloatMap) (pmin pmax:Z) (lo hi:fp32) : Prop :=
  mp_present F pmin /\ mp_present F pmax /\ mp_get F pmin=lo /\ mp_get F pmax=hi.

Lemma mp_lookup_some : forall F p v, mp_lookup F p=Some v -> mp_get F p=v.
Proof.
  induction F as [|[q x]F IH]; intros p v H; [discriminate|].
  cbn [mp_lookup mp_get] in *.
  destruct (Z.eqb p q); [inversion H; reflexivity|apply IH; exact H].
Qed.

Lemma mp_any_active : forall F U PT table offset K channels i,
  mp_pixel_readable_any F U PT table offset K channels ->
  0<=i<mp_pointer_count K ->
  mp_window F (mp_u64(mp_ptr_get PT(table+8*i)+offset)) channels.
Proof. intros F U PT table offset K channels i [_ H] Hi; exact (proj1 (H i Hi)). Qed.

Lemma mp_any_padding : forall F U PT table offset K channels i j,
  mp_pixel_readable_any F U PT table offset K channels ->
  0<=i<mp_pointer_count K -> channels<=j<channels+3 ->
  mp_readable_cell F U (mp_u64(mp_ptr_get PT(table+8*i)+offset)+4*j).
Proof. intros F U PT table offset K channels i j [_ H] Hi Hj; exact (proj2 (H i Hi) j Hj). Qed.

Lemma mp_old_pixel_embeds : forall F PT table offset K channels,
  0<=channels -> mp_pixel_readable F PT table offset K channels ->
  mp_pixel_readable_any F [] PT table offset K channels.
Proof.
  intros F PT table offset K channels HC [HP HR]; split; [exact HP|].
  intros i Hi. destruct (HR i Hi) as [Hp [Hn Hcells]]. split.
  - repeat split; try lia. intros j Hj; apply Hcells; lia.
  - intros j Hj; left; apply Hcells; lia.
Qed.
