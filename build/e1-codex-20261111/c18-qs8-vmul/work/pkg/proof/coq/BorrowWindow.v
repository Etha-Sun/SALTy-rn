From Coq Require Import ZArith List Lia String.
From SimpleC.SL Require Import Mem SeparationLogic.
From Qs8Model Require Import MemoryModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Fixpoint rd_erase_n (n:nat) (M:RDMap) (p:Z) : RDMap :=
 match n with O => M | S k => rd_erase_n k (rd_remove M p) (p+1) end.
Fixpoint rd_borrow_values (n:nat) (M:RDMap) (p:Z) : list Z :=
 match n with O => [] | S k => rd_get M p :: rd_borrow_values k (rd_remove M p) (p+1) end.
Lemma rd_window_tail : forall M p n,
 rd_window M p (1+n) -> rd_window (rd_remove M p) (p+1) n.
Proof.
 unfold rd_window,rd_present. intros M p n H i Hi.
 destruct (H (i+1) ltac:(lia)) as [v Hv]. exists v.
 rewrite rd_remove_other by lia.
 replace (p+1+i) with (p+(i+1)) by lia. exact Hv.
Qed.
Lemma char_full_cons : forall p n a l,
 CharArray.full p (1+n) (a::l) --||--
 p # Char |-> a ** CharArray.full (p+1) n l.
Proof.
 intros. rewrite CharArray.full_unfold, CharArray.seg_0_shift.
 unfold StoreCharAsElement.storeA, StoreCharAsElement.sizeA.
 rewrite sizeof_char.
 replace (p+0*1) with p by lia.
 replace (p+1*1) with (p+1) by lia.
 replace (1+n-1) with n by lia.
 unfold CharArray.seg, CharArray.full, store_array.
 reflexivity.
Qed.
Lemma rd_mem_borrow_window : forall n M p,
 rd_window M p (Z.of_nat n) ->
 rd_mem M |-- CharArray.full p (Z.of_nat n) (rd_borrow_values n M p) ** rd_mem (rd_erase_n n M p).
Proof.
 induction n as [|n IH]; intros M p H.
 - simpl. rewrite CharArray.full_empty. entailer!.
 - simpl rd_borrow_values. simpl rd_erase_n.
   rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) by lia.
   rewrite char_full_cons.
   assert (Hp : rd_present M p).
   { specialize (H 0 ltac:(lia)). replace (p+0) with p in H by lia. exact H. }
   sep_apply (rd_mem_extract M p Hp).
   assert (Ht : rd_window (rd_remove M p) (p+1) (Z.of_nat n)).
   { apply rd_window_tail. rewrite Nat2Z.inj_succ in H. replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in H by lia. exact H. }
   sep_apply (IH (rd_remove M p) (p+1) Ht). cancel.
Qed.
Print Assumptions rd_mem_borrow_window.
Lemma rd_mem_restore_window : forall n M p,
 rd_window M p (Z.of_nat n) ->
 CharArray.full p (Z.of_nat n) (rd_borrow_values n M p) ** rd_mem (rd_erase_n n M p) |-- rd_mem M.
Proof.
 induction n as [|n IH]; intros M p H.
 - simpl. rewrite CharArray.full_empty. entailer!.
 - simpl rd_borrow_values. simpl rd_erase_n.
   rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) by lia.
   rewrite char_full_cons.
   assert (Hp : rd_present M p).
   { specialize (H 0 ltac:(lia)). replace (p+0) with p in H by lia. exact H. }
   assert (Ht : rd_window (rd_remove M p) (p+1) (Z.of_nat n)).
   { apply rd_window_tail. rewrite Nat2Z.inj_succ in H. replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in H by lia. exact H. }
   sep_apply (IH (rd_remove M p) (p+1) Ht).
   sep_apply (rd_mem_restore M p Hp). cancel.
Qed.
Print Assumptions rd_mem_restore_window.
Locate sizeof_alias_type.
Locate sizeof_enum_type.
Locate sizeof_struct_type.
Locate sizeof_union_type.
Lemma rd_borrow_values_ext : forall n M Nmap p,
 (forall i, 0 <= i < Z.of_nat n -> M (p+i) = Nmap (p+i)) ->
 rd_borrow_values n M p = rd_borrow_values n Nmap p.
Proof.
 induction n as [|n IH]; intros M Nmap p H; [reflexivity|].
 simpl rd_borrow_values. f_equal.
 - assert (H0 : M p = Nmap p).
   { replace p with (p+0) by lia. apply H. rewrite Nat2Z.inj_succ. lia. }
   unfold rd_get. rewrite H0. reflexivity.
 - apply IH. intros i Hi. rewrite !rd_remove_other by lia.
   replace (p+1+i) with (p+(i+1)) by lia.
   apply H. rewrite Nat2Z.inj_succ. lia.
Qed.
Lemma rd_borrow_values_unerase : forall n M p,
 rd_borrow_values n (rd_remove M p) (p+1) = rd_borrow_values n M (p+1).
Proof.
 intros. apply rd_borrow_values_ext. intros i Hi.
 rewrite rd_remove_other by lia. reflexivity.
Qed.
Lemma rd_borrow_values_canonical : forall n M p,
 rd_borrow_values n M p = qs8_rd_values (Z.of_nat n) M p.
Proof.
 induction n as [|n IH]; intros M p.
 - reflexivity.
 - simpl rd_borrow_values. rewrite rd_borrow_values_unerase, IH.
   unfold qs8_rd_values. rewrite !Nat2Z.id. simpl List.seq. simpl List.map.
   rewrite Z.add_0_r. f_equal.
   rewrite <- (seq_shift n 0), map_map.
   apply map_ext. intro i. rewrite Nat2Z.inj_succ. f_equal. lia.
Qed.
Print Assumptions rd_borrow_values_canonical.
Definition rd_erase_z (n:Z) (M:RDMap) (p:Z) := rd_erase_n (Z.to_nat n) M p.
Lemma rd_mem_borrow_z : forall M p n,
 0 <= n -> rd_window M p n ->
 rd_mem M |-- CharArray.full p n (qs8_rd_values n M p) ** rd_mem (rd_erase_z n M p).
Proof.
 intros M p n Hn Hw.
 pose proof (rd_mem_borrow_window (Z.to_nat n) M p ltac:(rewrite Z2Nat.id by lia; exact Hw)) as H.
 rewrite rd_borrow_values_canonical, Z2Nat.id in H by lia. exact H.
Qed.
Lemma rd_mem_restore_z : forall M p n,
 0 <= n -> rd_window M p n ->
 CharArray.full p n (qs8_rd_values n M p) ** rd_mem (rd_erase_z n M p) |-- rd_mem M.
Proof.
 intros M p n Hn Hw.
 pose proof (rd_mem_restore_window (Z.to_nat n) M p ltac:(rewrite Z2Nat.id by lia; exact Hw)) as H.
 rewrite rd_borrow_values_canonical, Z2Nat.id in H by lia. exact H.
Qed.
Print Assumptions rd_mem_borrow_z.
Print Assumptions rd_mem_restore_z.

Definition rd_typed (MM:RDMap) : Prop := forall p, rd_present MM p -> -128 <= rd_get MM p <= 127.
Lemma rd_mem_typed : forall MM, rd_mem MM |-- “rd_typed MM”.
Proof. intros. apply rd_mem_range. Qed.
Print Assumptions rd_mem_typed.
