From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition four_frame (p n q:Z) (L:list fp32) :=
 FloatArray.full p q (sublist 0 q L) **
 FloatArray.full (p+4*(q+4)) (n-(q+4)) (sublist(q+4)n L).
Definition four_cells (p q:Z) (L:list fp32) :=
 p # Float |-> Znth q L fp32_zero **
 (p+4) # Float |-> Znth(q+1)L fp32_zero **
 (p+8) # Float |-> Znth(q+2)L fp32_zero **
 (p+12) # Float |-> Znth(q+3)L fp32_zero.
Lemma full_four_list : forall (p:Z) (L:list fp32),Zlength L=4 ->
 FloatArray.full p 4 L --||--four_cells p 0 L.
Proof.
 intros p L HL. rewrite Zlength_correct in HL.
 destruct L as[|a L];[cbn in HL;lia|].
 destruct L as[|b L];[cbn in HL;lia|].
 destruct L as[|c L];[cbn in HL;lia|].
 destruct L as[|d L];[cbn in HL;lia|].
 assert(E:L=nil)by(apply length_zero_iff_nil;cbn in HL;lia). subst L.
 unfold four_cells,FloatArray.full,store_array.
 cbn [store_array_rec Znth Z.to_nat Nat.add].
 unfold StoreFloatAsElement.storeA. repeat rewrite sizeof_float.
 repeat first[rewrite Znth0_cons|rewrite Znth_cons by lia].
 replace(p+0*4)with p by ring.
 split;entailer!.
Qed.
Lemma full_window_open : forall (p n q width:Z) (L:list fp32),
 0<=q ->0<=width ->q+width<=n ->
 FloatArray.full p n L |--
 FloatArray.full(p+4*q)width(sublist q(q+width)L) **
 FloatArray.full p q(sublist 0 q L) **
 FloatArray.full(p+4*(q+width))(n-(q+width))(sublist(q+width)n L).
Proof.
 intros p n q width L HQ HW HN.
 sep_apply(FloatArray.full_split_to_full p q n L);[|lia]. rewrite sizeof_float.
 sep_apply(FloatArray.full_split_to_full(p+q*4)width(n-q)(sublist q n L));[|lia].
 rewrite sizeof_float. rewrite!Zsublist_Zsublist by lia.
 replace(0+q)with q by ring. replace(width+q)with(q+width)by ring.
 replace(n-q+q)with n by ring.
 replace(p+q*4+width*4)with(p+4*(q+width))by ring.
 replace(p+q*4)with(p+4*q)by ring.
 replace(n-q-width)with(n-(q+width))by ring. entailer!.
Qed.
Lemma full_window_close : forall (p n q width:Z) (L:list fp32),
 0<=q ->0<=width ->q+width<=n ->Zlength L=n ->
 FloatArray.full(p+4*q)width(sublist q(q+width)L) **
 FloatArray.full p q(sublist 0 q L) **
 FloatArray.full(p+4*(q+width))(n-(q+width))(sublist(q+width)n L) |--
 FloatArray.full p n L.
Proof.
 intros p n q width L HQ HW HN HL.
 pose proof(FloatArray.full_merge_to_full(p+4*q)width(n-q)
  (sublist q(q+width)L)(sublist(q+width)n L)ltac:(lia))as H1.
 rewrite sizeof_float in H1.
 replace(p+4*q+width*4)with(p+4*(q+width))in H1 by ring.
 replace(n-q-width)with(n-(q+width))in H1 by ring.
 assert(E1:sublist q(q+width)L++sublist(q+width)n L=sublist q n L).
 { symmetry. apply sublist_split;lia. }
 rewrite E1 in H1. sep_apply H1.
 pose proof(FloatArray.full_merge_to_full p q n(sublist 0 q L)(sublist q n L)ltac:(lia))as H2.
 rewrite sizeof_float in H2. replace(p+q*4)with(p+4*q)in H2 by ring.
 rewrite <-(sublist_split 0 n q L ltac:(lia) ltac:(lia)) in H2.
 rewrite(sublist_self L n ltac:(lia))in H2.
 sep_apply H2. entailer!.
Qed.
Lemma four_view_open : forall (p n q:Z) (L:list fp32),
 0<=q ->q+4<=n ->Zlength L=n ->
 FloatArray.full p n L |--four_cells(p+4*q)q L **four_frame p n q L.
Proof.
 intros p n q L HQ HN HL.
 sep_apply(full_window_open p n q 4 L HQ ltac:(lia) HN).
 rewrite(full_four_list(p+4*q)(sublist q(q+4)L)ltac:(rewrite Zlength_sublist;lia)).
 unfold four_cells,four_frame. repeat rewrite Znth_sublist by lia.
 replace(0+q)with q by ring. replace(1+q)with(q+1)by ring.
 replace(2+q)with(q+2)by ring. replace(3+q)with(q+3)by ring.
 replace(0+1+q)with(q+1)by ring. replace(0+2+q)with(q+2)by ring.
 replace(0+3+q)with(q+3)by ring. entailer!.
Qed.
Lemma four_view_close : forall (p n q:Z) (L:list fp32),
 0<=q ->q+4<=n ->Zlength L=n ->
 four_cells(p+4*q)q L **four_frame p n q L |--FloatArray.full p n L.
Proof.
 intros p n q L HQ HN HL.
 eapply derivable1_trans;[|apply(full_window_close p n q 4 L HQ ltac:(lia) HN HL)].
 rewrite(full_four_list(p+4*q)(sublist q(q+4)L)ltac:(rewrite Zlength_sublist;lia)).
 unfold four_cells,four_frame. repeat rewrite Znth_sublist by lia.
 replace(0+q)with q by ring. replace(1+q)with(q+1)by ring.
 replace(2+q)with(q+2)by ring. replace(3+q)with(q+3)by ring.
 replace(0+1+q)with(q+1)by ring. replace(0+2+q)with(q+2)by ring.
 replace(0+3+q)with(q+3)by ring. entailer!.
Qed.
Print Assumptions four_view_open.
Print Assumptions four_view_close.
