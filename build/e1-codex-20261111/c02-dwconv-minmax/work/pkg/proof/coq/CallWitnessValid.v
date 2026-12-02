From Coq Require Import ZArith List Lia.
From Dwconv Require Export CallWitnessData.
Import ListNotations. Local Open Scope Z_scope.
Lemma hw_addresses_in : forall n p i,0<=i<Z.of_nat n ->In(p+4*i)(hw_addresses p n).
Proof.
 induction n as[|n IH];intros p i Hi;[cbn in Hi;lia|].
 cbn[hw_addresses]. destruct(Z.eq_dec i 0)as[->|Hn].
 - left;lia.
 - right. replace(p+4*i)with(p+4+4*(i-1))by lia. apply IH;lia.
Qed.
Lemma hw_map_fst : forall xs p,map fst(hw_map p xs)=hw_addresses p(length xs).
Proof. induction xs;intros;cbn[hw_map map hw_addresses fst];[reflexivity|rewrite IHxs;reflexivity]. Qed.
Lemma cw_read_window : forall index count,0<=index ->0<=count ->index+count<=28 ->
 dw_window cw_F(368+4*index)count.
Proof.
 intros index count Hi Hc Hend. unfold dw_window. split;[lia|]. split;[lia|].
 intros i Hr. apply cex_address_present. unfold cw_F. rewrite map_app,hw_map_fst.
 apply in_or_app;left. change(length cw_values)with 28%nat.
 replace(368+4*index+4*i)with(368+4*(index+i))by lia. apply hw_addresses_in;lia.
Qed.
Lemma cw_valid : forall out,0<out ->dw_valid cw_F cw_P(hw_addresses out 4)(cw_geometry out).
Proof.
 intros out Hout. unfold dw_valid. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split.
 - change(dw_window cw_F 368 16). exact(cw_read_window 0 16 ltac:(lia) ltac:(lia) ltac:(lia)).
 - intros pixel Hp. change(0<=pixel<1)in Hp. assert(pixel=0)by lia;subst pixel. split.
   + change(dw_ptr_window cw_P 344 3). unfold dw_ptr_window.
     split;[lia|]. split;[lia|]. intros i Hi.
     assert(i=0 \/ i=1 \/ i=2)by lia. destruct H as[H0|[H1|H2]];subst i;vm_compute;intuition congruence.
   + split.
     * intros t Ht. assert(t=0 \/ t=1 \/ t=2)by lia. destruct H as[Ht0|[Ht1|Ht2]];subst t.
       all: split;try(vm_compute;discriminate).
       -- change(dw_window cw_F 432 4). exact(cw_read_window 16 4 ltac:(lia) ltac:(lia) ltac:(lia)).
       -- change(dw_window cw_F 448 4). exact(cw_read_window 20 4 ltac:(lia) ltac:(lia) ltac:(lia)).
       -- change(dw_window cw_F 464 4). exact(cw_read_window 24 4 ltac:(lia) ltac:(lia) ltac:(lia)).
     * change(dw_write_window(hw_addresses out 4)out 4). unfold dw_write_window.
       split;[exact Hout|]. split;[lia|]. intros i Hi. apply hw_addresses_in;exact Hi.
Qed.
Print Assumptions cw_valid.
