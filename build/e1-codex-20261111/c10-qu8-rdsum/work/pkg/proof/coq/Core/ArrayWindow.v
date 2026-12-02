From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qu8Rdsum Require Export MemoryModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint rd_bytes (M:RDMap) (p:Z) (n:nat) : list Z :=
 match n with O => [] | S k => rd_get M p :: rd_bytes (rd_remove M p) (p+1) k end.
Fixpoint rd_drop (M:RDMap) (p:Z) (n:nat) : RDMap :=
 match n with O => M | S k => rd_drop (rd_remove M p) (p+1) k end.

Lemma window_head : forall M p n,rd_window M p (Z.of_nat (S n)) -> rd_present M p.
Proof. intros M p n H;replace p with (p+0) by lia;apply H;split;[lia|rewrite Nat2Z.inj_succ;lia]. Qed.
Lemma window_tail : forall M p n,rd_window M p (Z.of_nat (S n)) ->
 rd_window (rd_remove M p) (p+1) (Z.of_nat n).
Proof.
 intros M p n H i Hi;unfold rd_present;rewrite rd_remove_other by lia.
 replace (p+1+i) with (p+(i+1)) by lia.
 apply H;rewrite Nat2Z.inj_succ;lia.
Qed.

Lemma uchar_singleton : forall p v,
 UCharArray.full p 1 [v] --||-- p # UChar |-> v.
Proof.
 intros;unfold UCharArray.full,store_array;cbn.
 unfold StoreUCharAsElement.storeA.
 try rewrite sizeof_uchar;replace (p+0*1) with p by lia.
 cbn;repeat rewrite Z.add_0_r.
 split;entailer!.
Qed.

Lemma uchar_cons : forall p n v L,0<=n ->
 UCharArray.full p (n+1) (v::L) --||--
 p # UChar |-> v ** UCharArray.full (p+1) n L.
Proof.
 intros p n v L Hn;split.
 - rewrite UCharArray.full_unfold.
   sep_apply UCharArray.seg_to_full.
   unfold StoreUCharAsElement.storeA,StoreUCharAsElement.sizeA.
   rewrite sizeof_uchar.
   replace (p+0*1) with p by lia.
   replace (p+1*1) with (p+1) by lia.
   replace (n+1-1) with n by lia.
   entailer!.
 - rewrite <- uchar_singleton.
   replace (p+1) with (p+1*StoreUCharAsElement.sizeA) by (unfold StoreUCharAsElement.sizeA;rewrite sizeof_uchar;lia).
   replace n with (n+1-1) at 1 by lia.
   exact (UCharArray.full_merge_to_full p 1 (n+1) [v] L ltac:(lia)).
Qed.

Lemma rd_window_extract : forall n M p,
 rd_window M p (Z.of_nat n) ->
 rd_mem M |-- UCharArray.full p (Z.of_nat n) (rd_bytes M p n) ** rd_mem (rd_drop M p n).
Proof.
 induction n as [|n IH];intros M p HW.
 - change (rd_mem M |-- UCharArray.full p 0 [] ** rd_mem M).
   rewrite UCharArray.full_empty;entailer!.
 - cbn [rd_bytes rd_drop]. rewrite Nat2Z.inj_succ.
   replace (Z.succ (Z.of_nat n)) with (Z.of_nat n+1) by lia.
   rewrite uchar_cons by lia.
   sep_apply (rd_mem_extract M p (window_head M p n HW)).
   sep_apply (IH (rd_remove M p) (p+1) (window_tail M p n HW)).
   entailer!.
Qed.

Lemma rd_window_restore : forall n M p,
 rd_window M p (Z.of_nat n) ->
 UCharArray.full p (Z.of_nat n) (rd_bytes M p n) ** rd_mem (rd_drop M p n) |-- rd_mem M.
Proof.
 induction n as [|n IH];intros M p HW.
 - change (UCharArray.full p 0 [] ** rd_mem M |-- rd_mem M).
   rewrite UCharArray.full_empty;entailer!.
 - cbn [rd_bytes rd_drop]. rewrite Nat2Z.inj_succ.
   replace (Z.succ (Z.of_nat n)) with (Z.of_nat n+1) by lia.
   rewrite uchar_cons by lia.
   sep_apply (IH (rd_remove M p) (p+1) (window_tail M p n HW)).
   sep_apply (rd_mem_restore M p (window_head M p n HW)).
   entailer!.
Qed.
Print Assumptions uchar_cons.
Print Assumptions rd_window_extract.
Print Assumptions rd_window_restore.

Definition rd_read (M:RDMap) (p n:Z) := rd_bytes M p (Z.to_nat n).
Definition rd_cut (M:RDMap) (p n:Z) := rd_drop M p (Z.to_nat n).
Lemma rd_read_extract : forall M p n,0<=n -> rd_window M p n ->
 rd_mem M |-- UCharArray.full p n (rd_read M p n) ** rd_mem (rd_cut M p n).
Proof.
 intros M p n Hn HW;unfold rd_read,rd_cut.
 pose proof (rd_window_extract (Z.to_nat n) M p) as H.
 rewrite Z2Nat.id in H by lia. apply H;assumption.
Qed.
Lemma rd_read_restore : forall M p n,0<=n -> rd_window M p n ->
 UCharArray.full p n (rd_read M p n) ** rd_mem (rd_cut M p n) |-- rd_mem M.
Proof.
 intros M p n Hn HW;unfold rd_read,rd_cut.
 pose proof (rd_window_restore (Z.to_nat n) M p) as H.
 rewrite Z2Nat.id in H by lia. apply H;assumption.
Qed.
Print Assumptions rd_read_extract.
Print Assumptions rd_read_restore.

Lemma rd_bytes_length : forall n M p,Zlength (rd_bytes M p n) = Z.of_nat n.
Proof.
 induction n as [|n IH];intros;cbn [rd_bytes];[reflexivity|].
 rewrite Zlength_cons,IH,Nat2Z.inj_succ;lia.
Qed.
Lemma rd_bytes_nth : forall n M p j,0<=j<Z.of_nat n ->
 Znth j (rd_bytes M p n) 0 = rd_get M (p+j).
Proof.
 induction n as [|n IH];intros M p j Hj;[cbn in Hj;lia|].
 cbn [rd_bytes]. destruct (Z.eq_dec j 0) as [->|Hj0].
 - rewrite Znth0_cons,Z.add_0_r;reflexivity.
 - rewrite Znth_cons by lia.
   rewrite IH by (rewrite Nat2Z.inj_succ in Hj;lia).
   unfold rd_get;rewrite rd_remove_other by lia.
   replace (p+1+(j-1)) with (p+j) by lia;reflexivity.
Qed.
Lemma rd_read_nth : forall M p n j,0<=n -> 0<=j<n ->
 Znth j (rd_read M p n) 0 = rd_get M (p+j).
Proof. intros;unfold rd_read;apply rd_bytes_nth;rewrite Z2Nat.id by lia;assumption. Qed.
Print Assumptions rd_read_nth.
