From Coq Require Import ZArith List Lia.
From VektoRvv Require Import RvvArray.
From C17Packw Require Export OutputArrayLoan.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.

Fixpoint c17_sparse_rest_nat (n:nat) (W:list Z) (p:Z) : list Z :=
 match n with O=>W | S k=>c17_sparse_rest_nat k (remove Z.eq_dec p W) (p+8) end.
Fixpoint c17_sparse_write_nat (n:nat) (p:Z) (L:list Z) (O:PWOutput) : PWOutput :=
 match n with O=>O | S k=>pw_output_put (c17_sparse_write_nat k (p+8) (tl L) O) p (hd 0 L) end.
Definition c17_sparse_rest W O p n := pw_output (c17_sparse_rest_nat (Z.to_nat n) W p) O.
Definition c17_sparse_write O p n L := c17_sparse_write_nat (Z.to_nat n) p L O.
Definition c17_sparse_window W p n := 0<=n /\ forall i, 0<=i<n -> In (p+8*i) W.
Lemma c17_sparse_window_contiguous : forall W p m n,
 pw_write_window W p m -> 0<=n -> 2*n<=m -> c17_sparse_window W p n.
Proof. intros W p m n [_ [_ H]] Hn Hm. split; [lia|]. intros i Hi.
 replace (p+8*i) with (p+4*(2*i)) by ring. apply H. lia. Qed.
Lemma c17_sparse_window_remove : forall W p n,
 c17_sparse_window W p (1+n) -> 0<=n ->
 c17_sparse_window (remove Z.eq_dec p W) (p+8) n.
Proof. intros W p n [_ H] Hn. split; [lia|]. intros i Hi.
 apply in_in_remove; [lia|]. specialize(H (1+i) ltac:(lia)).
 replace (p+8*(1+i)) with (p+8+8*i) in H by ring. exact H. Qed.
Lemma c17_sparse_loan_nat : forall n W O p,
 NoDup W -> c17_sparse_window W p (Z.of_nat n) ->
 pw_output W O |-- rv_sparse_undef_nat p 8 n ** pw_output (c17_sparse_rest_nat n W p) O.
Proof.
 induction n as [|n IH]; intros W O p Hnd Hw.
 - cbn [c17_sparse_rest_nat rv_sparse_undef_nat]. entailer!.
 - rewrite Nat2Z.inj_succ in Hw.
   replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in Hw by lia.
   assert (Hp:In p W) by (destruct Hw as [_ H]; specialize(H 0 ltac:(lia)); replace(p+8*0)with p in H by lia; exact H).
   specialize(IH (remove Z.eq_dec p W) O (p+8) (c17_out_remove_nodup W p Hnd)
     (c17_sparse_window_remove W p (Z.of_nat n) Hw ltac:(lia))).
   cbn [c17_sparse_rest_nat rv_sparse_undef_nat].
   sep_apply (proj1(pw_output_loan W O p Hnd Hp)). unfold pw_output_rest.
   sep_apply pw_output_forget_cell. sep_apply IH. entailer!.
Qed.
Lemma c17_sparse_return_nat : forall n W O p L,
 NoDup W -> c17_sparse_window W p (Z.of_nat n) ->
 rv_sparse_full_nat p 8 n L ** pw_output (c17_sparse_rest_nat n W p) O |--
 pw_output W (c17_sparse_write_nat n p L O).
Proof.
 induction n as [|n IH]; intros W O p L Hnd Hw.
 - cbn [c17_sparse_rest_nat c17_sparse_write_nat rv_sparse_full_nat]. entailer!.
 - rewrite Nat2Z.inj_succ in Hw.
   replace (Z.succ (Z.of_nat n)) with (1+Z.of_nat n) in Hw by lia.
   assert (Hp:In p W) by (destruct Hw as [_ H]; specialize(H 0 ltac:(lia)); replace(p+8*0)with p in H by lia; exact H).
   specialize(IH (remove Z.eq_dec p W) O (p+8) (tl L) (c17_out_remove_nodup W p Hnd)
     (c17_sparse_window_remove W p (Z.of_nat n) Hw ltac:(lia))).
   cbn [c17_sparse_rest_nat c17_sparse_write_nat rv_sparse_full_nat].
   sep_apply IH.
   sep_apply (pw_output_writeback W (c17_sparse_write_nat n (p+8) (tl L) O) p (hd 0 L) Hnd Hp).
   entailer!.
Qed.
Theorem c17_sparse_loan : forall W O p n,
 NoDup W -> c17_sparse_window W p n ->
 pw_output W O |-- rv_sparse_undef p 8 n ** c17_sparse_rest W O p n.
Proof. intros W O p n Hnd [Hn Hw]. unfold rv_sparse_undef,c17_sparse_rest.
 apply c17_sparse_loan_nat; [assumption|]. rewrite Z2Nat.id by lia. split; assumption. Qed.
Theorem c17_sparse_return : forall W O p n L,
 NoDup W -> c17_sparse_window W p n ->
 rv_sparse_full p 8 n L ** c17_sparse_rest W O p n |-- pw_output W (c17_sparse_write O p n L).
Proof. intros W O p n L Hnd [Hn Hw]. unfold rv_sparse_full,c17_sparse_rest,c17_sparse_write.
 apply c17_sparse_return_nat; [assumption|]. rewrite Z2Nat.id by lia. split; assumption. Qed.
Print Assumptions c17_sparse_loan.
Print Assumptions c17_sparse_return.
