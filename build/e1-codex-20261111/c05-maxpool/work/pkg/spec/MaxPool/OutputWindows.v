(* Arbitrary initialized/uninitialized output windows, without changing any
   Some value or inventing a value for None. Read views are equivalences. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic.
From MaxPool Require Import MemoryModel OutputFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

Definition mp_option_cell (p:Z) (v:option fp32) : Assertion :=
  match v with Some x=>p # Float |-> x | None=>p # Float |->_ end.
Fixpoint mp_option_cells (p:Z) (L:list (option fp32)) : Assertion :=
  match L with []=>emp | v::rest=>mp_option_cell p v**mp_option_cells (p+4) rest end.
Fixpoint mp_ovalues_n (O:MPOutput) (p:Z) (n:nat) : list (option fp32) :=
  match n with O=>[] | S k=>O p::mp_ovalues_n O (p+4) k end.
Fixpoint mp_addr_pop_window (W:list Z) (p:Z) (n:nat) : list Z :=
  match n with O=>W | S k=>mp_addr_pop_window (mp_addr_pop W p) (p+4) k end.

Lemma mp_addr_pop_preserves_other : forall W p q,
  p<>q -> In q W -> In q (mp_addr_pop W p).
Proof.
  intros W;induction W as [|r W IH];intros p q Hpq Hq;[contradiction|].
  cbn [mp_addr_pop];destruct (Z.eqb_spec p r);subst.
  - destruct Hq as [E|Hq];[congruence|exact Hq].
  - cbn;destruct Hq as [E|Hq];[left;exact E|right;apply IH;assumption].
Qed.

Lemma mp_write_window_pop_head : forall W p n,
  mp_write_window W p (Z.of_nat (S n)) ->
  mp_write_window (mp_addr_pop W p) (p+4) (Z.of_nat n).
Proof.
  intros W p n [Hp [Hn Hcells]];unfold mp_write_window;split;[lia|].
  split;[lia|];intros j Hj;apply mp_addr_pop_preserves_other;[lia|].
  replace (p+4+4*j) with (p+4*(j+1)) by lia;apply Hcells;rewrite Nat2Z.inj_succ;lia.
Qed.

Lemma mp_out_window_cells : forall n W O p,
  mp_write_window W p (Z.of_nat n) ->
  mp_out W O --||-- mp_option_cells p (mp_ovalues_n O p n)**
    mp_out (mp_addr_pop_window W p n) O.
Proof.
  intros n;induction n as [|n IH];intros W O p Hwin.
  - cbn [mp_ovalues_n mp_option_cells mp_addr_pop_window];split;entailer!.
  - assert (Hp:In p W).
    { destruct Hwin as [_ [_ Hcells]];replace p with (p+4*0) by lia;apply Hcells;lia. }
    destruct (mp_out_pop W O p Hp) as [Hfirst Hback].
    destruct (IH (mp_addr_pop W p) O (p+4) (mp_write_window_pop_head W p n Hwin)) as [Htail Htailback].
    cbn [mp_ovalues_n mp_option_cells mp_addr_pop_window].
    change (mp_out W O --||-- mp_out_cell O p**
      mp_option_cells (p+4) (mp_ovalues_n O (p+4) n)**
      mp_out (mp_addr_pop_window (mp_addr_pop W p) (p+4) n) O).
    split.
    + sep_apply Hfirst;sep_apply Htail;entailer!.
    + sep_apply Htailback;sep_apply Hback;entailer!.
Qed.

Lemma mp_option_cons_mixed : forall p L v,
  FloatArray.mixed_full p (Zlength(v::L)) (v::L) --||--
  mp_option_cell p v**FloatArray.mixed_full (p+4) (Zlength L) L.
Proof.
  intros p L v;rewrite FloatArray.mixed_full_unfold,FloatArray.mixed_seg_0_shift.
  rewrite Zlength_cons;unfold StoreFloatAsElement.sizeA;change (sizeof(FLOAT)) with 4.
  replace (p+1*4) with (p+4) by lia.
  replace (Z.succ(Zlength L)-1) with (Zlength L) by lia.
  unfold FloatArray.mixed_seg,FloatArray.mixed_full,store_array,
    FloatArray.mixedstoreA,StoreFloatAsElement.storeA,StoreFloatAsElement.undefstoreA,mp_option_cell.
  replace (p+0*4) with p by lia.
  destruct v;split;csimpl;entailer!.
  all:rewrite Z.mul_0_l,Z.add_0_r;entailer!.
Qed.

Lemma mp_option_cells_mixed : forall L p,
  mp_option_cells p L --||-- FloatArray.mixed_full p (Zlength L) L.
Proof.
  intros xs;induction xs as [|v xs IH];intros p.
  - cbn [mp_option_cells];unfold FloatArray.mixed_full,store_array;cbn;split;entailer!.
  - cbn [mp_option_cells];rewrite (IH (p+4)),mp_option_cons_mixed;split;entailer!.
Qed.

Lemma mp_ovalues_n_length : forall n O p, Zlength(mp_ovalues_n O p n)=Z.of_nat n.
Proof.
  intros n;induction n;intros O p;[reflexivity|].
  cbn [mp_ovalues_n];rewrite Zlength_cons,IHn,Nat2Z.inj_succ;lia.
Qed.

Lemma mp_out_mixed_window : forall n W O p,
  mp_write_window W p (Z.of_nat n) ->
  mp_out W O --||-- FloatArray.mixed_full p (Z.of_nat n) (mp_ovalues_n O p n)**
    mp_out (mp_addr_pop_window W p n) O.
Proof.
  intros n W O p Hwin;rewrite (mp_out_window_cells n W O p Hwin),
    mp_option_cells_mixed,mp_ovalues_n_length;split;entailer!.
Qed.
