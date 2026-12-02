From Coq Require Import ZArith List Lia.
From Dwconv Require Import SourceWitness SourceFacts.
Import ListNotations. Local Open Scope Z_scope.
Lemma cex_address_present : forall F p, In p(map fst F) -> dw_present F p.
Proof.
 induction F as[|[q v] F IH];intros p H;[inversion H|].
 unfold dw_present in *. cbn in *.
 destruct(Z.eqb_spec p q)as[->|Hn].
 - left;reflexivity.
 - right. apply IH. destruct H as[H|H];[congruence|assumption].
Qed.
Ltac cex_membership := first[
 apply cex_address_present;cbn[cex_F map seq app fst];repeat first[solve[left;reflexivity]|right]
 |vm_compute;repeat first[solve[left;reflexivity]|right]].
Lemma cex_valid : dw_valid cex_F cex_P cex_W witness_geometry.
Proof.
 unfold dw_valid. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split.
 - change(dw_window cex_F 1024 16).
   unfold dw_window. split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
destruct(Z.eq_dec i 3)as[->|H3];[cex_membership|].
destruct(Z.eq_dec i 4)as[->|H4];[cex_membership|].
destruct(Z.eq_dec i 5)as[->|H5];[cex_membership|].
destruct(Z.eq_dec i 6)as[->|H6];[cex_membership|].
destruct(Z.eq_dec i 7)as[->|H7];[cex_membership|].
destruct(Z.eq_dec i 8)as[->|H8];[cex_membership|].
destruct(Z.eq_dec i 9)as[->|H9];[cex_membership|].
destruct(Z.eq_dec i 10)as[->|H10];[cex_membership|].
destruct(Z.eq_dec i 11)as[->|H11];[cex_membership|].
destruct(Z.eq_dec i 12)as[->|H12];[cex_membership|].
destruct(Z.eq_dec i 13)as[->|H13];[cex_membership|].
destruct(Z.eq_dec i 14)as[->|H14];[cex_membership|].
destruct(Z.eq_dec i 15)as[->|H15];[cex_membership|].
lia.
 - intros pixel Hp. change(0<=pixel<1)in Hp. assert(pixel=0)by lia;subst pixel.
   split.
   + change(dw_ptr_window cex_P 256 3). unfold dw_ptr_window.
     split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
lia.
   + split.
     * intros t Ht. assert(t=0 \/ t=1 \/ t=2)by lia.
       destruct H as[H|[H|H]];subst t.
       all: (split;[vm_compute;discriminate|];
         lazymatch goal with |-dw_window _ (dw_input_row _ _ 0 0) _=>change(dw_window cex_F 16384 4) | |-dw_window _ (dw_input_row _ _ 0 1) _=>change(dw_window cex_F 32768 4) | |-dw_window _ (dw_input_row _ _ 0 2) _=>change(dw_window cex_F 49152 4) end;unfold dw_window;
         split;[lia|];split;[lia|];intros i Hi).
       all: (destruct(Z.eq_dec i 0)as[->|H0];[solve[cex_membership]|];destruct(Z.eq_dec i 1)as[->|H1];[solve[cex_membership]|];destruct(Z.eq_dec i 2)as[->|H2];[solve[cex_membership]|];destruct(Z.eq_dec i 3)as[->|H3];[solve[cex_membership]|];lia).
     * change(dw_write_window cex_W 4096 4). unfold dw_write_window.
       split;[lia|]. split;[lia|]. intros i Hi.
destruct(Z.eq_dec i 0)as[->|H0];[cex_membership|].
destruct(Z.eq_dec i 1)as[->|H1];[cex_membership|].
destruct(Z.eq_dec i 2)as[->|H2];[cex_membership|].
destruct(Z.eq_dec i 3)as[->|H3];[cex_membership|].
lia.
Qed.
Print Assumptions cex_valid.
