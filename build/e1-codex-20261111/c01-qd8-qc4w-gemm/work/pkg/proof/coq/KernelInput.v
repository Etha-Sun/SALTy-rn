From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma slice_head_nat : forall lo hi (L:list Z),
 (lo<hi)%nat ->(hi<=length L)%nat ->
 skipn lo (firstn hi L)=nth lo L 0 :: skipn (S lo) (firstn hi L).
Proof.
 induction lo as [|lo IH];intros hi L Hlt Hlen;destruct hi;try lia;
 destruct L as [|x L];try (cbn in Hlen;lia);cbn;[reflexivity|].
 apply IH;cbn in *;lia.
Qed.
Lemma slice_head : forall lo hi (L:list Z),
 0<=lo<hi ->hi<=Zlength L ->
 sublist lo hi L=Znth lo L 0 :: sublist (lo+1) hi L.
Proof.
 intros lo hi L Hlo Hhi;unfold sublist,Znth.
 replace (Z.to_nat(lo+1)) with (S(Z.to_nat lo)) by lia.
 apply slice_head_nat;rewrite Zlength_correct in Hhi;lia.
Qed.
Lemma open_input_pair : forall (ab n d:Z) A,
 0<=d ->d+2<=n ->
 CharArray.full ab n A |--
 CharArray.full ab d (sublist 0 d A) **
 ((ab+d) # Char |-> Znth d A 0) **
 ((ab+d+1) # Char |-> Znth (d+1) A 0) **
 CharArray.full (ab+d+2) (n-d-2) (sublist (d+2) n A).
Proof.
 intros ab n d A Hd Hn.
 prop_apply(CharArray.full_Zlength ab n A);Intros.
 sep_apply(CharArray.full_split_to_full ab d n A);try lia.
 rewrite (slice_head d n A) by lia.
 rewrite CharArray.full_unfold.
 rewrite (slice_head (d+1) n A) by lia.
 replace (d+1+1) with (d+2) by lia.
 rewrite CharArray.seg_unfold.
 sep_apply(CharArray.seg_to_full (ab+d*StoreCharAsElement.sizeA) 2 (n-d) (sublist (d+2) n A)).
 unfold StoreCharAsElement.storeA,StoreCharAsElement.sizeA.
 rewrite sizeof_char.
 replace (ab+d*1) with (ab+d) by ring.
 replace (ab+d+0*1) with (ab+d) by ring.
 replace (ab+d+1*1) with (ab+d+1) by ring.
 replace (ab+d+2*1) with (ab+d+2) by ring.
 entailer!.
Qed.
Print Assumptions open_input_pair.

Lemma split_prefix : forall n d (A:list Z),
 0<=d<=n ->Zlength A=n ->sublist 0 d A ++ sublist d n A=A.
Proof.
 intros n d A Hd HL;unfold sublist;cbn [Z.to_nat skipn].
 replace (Z.to_nat n) with (length A) by (rewrite Zlength_correct in HL;lia).
 rewrite firstn_all;apply firstn_skipn.
Qed.

Lemma close_input_pair : forall (ab n d:Z) A,
 0<=d ->d+2<=n ->Zlength A=n ->
 CharArray.full ab d (sublist 0 d A) **
 ((ab+d) # Char |-> Znth d A 0) **
 ((ab+d+1) # Char |-> Znth (d+1) A 0) **
 CharArray.full (ab+d+2) (n-d-2) (sublist (d+2) n A) |--
 CharArray.full ab n A.
Proof.
 intros ab n d A Hd Hn HL.
 replace ((ab+d) # Char |-> Znth d A 0) with
 (StoreCharAsElement.storeA ab d (Znth d A 0)) by
 (unfold StoreCharAsElement.storeA;rewrite sizeof_char;replace (ab+d*1) with (ab+d) by ring;reflexivity).
 replace ((ab+d+1) # Char |-> Znth (d+1) A 0) with
 (StoreCharAsElement.storeA ab (d+1) (Znth (d+1) A 0)) by
 (unfold StoreCharAsElement.storeA;rewrite sizeof_char;replace (ab+(d+1)*1) with (ab+d+1) by ring;reflexivity).
 sep_apply(CharArray.seg_single ab d (Znth d A 0)).
 sep_apply(CharArray.seg_single ab (d+1) (Znth (d+1) A 0)).
 sep_apply(CharArray.full_to_seg ab d (sublist 0 d A)).
 sep_apply(CharArray.full_to_seg (ab+d+2) (n-d-2) (sublist (d+2) n A)).
 replace (ab+d+2) with (ab+(d+2)*StoreCharAsElement.sizeA) by (unfold StoreCharAsElement.sizeA;rewrite sizeof_char;ring).
 rewrite <-CharArray.seg_shift.
 replace (d+1+1) with (d+2) by lia.
 replace (0+(d+2)) with (d+2) by lia.
 replace (d+2+0) with (d+2) by lia.
 replace (d+2+(n-d-2)) with n by lia.
 replace (n-d-2+(d+2)) with n by lia.
 sep_apply(CharArray.seg_merge_to_seg ab 0 d (d+1));try lia.
 sep_apply(CharArray.seg_merge_to_seg ab 0 (d+1) (d+2));try lia.
 sep_apply(CharArray.seg_merge_to_full ab 0 (d+2) n);try lia.
 replace (ab+0*StoreCharAsElement.sizeA) with ab by ring.
 replace (n-0) with n by lia.
 repeat rewrite <-app_assoc.
 cbn [app].
 assert (E:sublist 0 d A ++ (Znth d A 0 :: Znth (d+1) A 0 :: sublist (d+2) n A)=A).
 { replace (d+2) with (d+1+1) by lia.
   rewrite <-slice_head by lia;rewrite <-slice_head by lia.
   apply split_prefix;lia. }
 rewrite E. rewrite Z.mul_0_l,Z.add_0_r. entailer!.
Qed.
Print Assumptions close_input_pair.
