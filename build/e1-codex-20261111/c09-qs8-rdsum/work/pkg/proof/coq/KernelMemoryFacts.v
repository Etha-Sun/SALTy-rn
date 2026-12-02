From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From Qs8Rdsum Require Import RvvState.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma e1_inputs_window : forall M b rows ch s r col width,
 e1_inputs M b rows ch s -> 0<=r<rows -> 0<=col -> col+width<=ch+7 ->
 rd_window M (b+r*s+col) width.
Proof. intros M b rows ch s r col width Hin Hr Hcol Hwidth i Hi.
 replace (b+r*s+col+i) with (e1_row_address b s r (col+i)) by (unfold e1_row_address;ring).
 apply Hin;lia. Qed.
Lemma e1_mem_addresses : forall M,rd_mem M |--
 “forall p:Z,rd_present M p -> 0<=p<=18446744073709551615”.
Proof. unfold derivable1,coq_prop,rd_mem;intros M h [Hs[Ht H]] p [v Hp].
 specialize(H p);rewrite Hp in H;destruct H as[Hvalid _].
 change(p>=0 /\ p<=18446744073709551615)in Hvalid;lia. Qed.
Lemma rd_bytes_length : forall n M p,Zlength(rd_bytes M p n)=Z.of_nat n.
Proof. induction n;intros;cbn [rd_bytes];[reflexivity|rewrite Zlength_cons,IHn,Nat2Z.inj_succ;lia]. Qed.
Lemma rd_read_length : forall M p n,0<=n -> Zlength(rd_read M p n)=n.
Proof. intros;unfold rd_read;rewrite rd_bytes_length,Z2Nat.id by lia;reflexivity. Qed.
Lemma rd_bytes_nth : forall n M p j,0<=j<Z.of_nat n ->
 Znth j (rd_bytes M p n) 0=rd_get M(p+j).
Proof.
 induction n as[|n IH];intros M p j Hj;[lia|].
 cbn [rd_bytes]. destruct(Z.eq_dec j 0)as[->|Hj0].
 - rewrite Znth0_cons;f_equal;lia.
 - rewrite Znth_cons by lia. rewrite IH by (rewrite Nat2Z.inj_succ in Hj;lia).
   replace(p+1+(j-1))with(p+j)by lia. unfold rd_get;rewrite (rd_remove_other M p (p+j)) by lia;reflexivity.
Qed.
Lemma rd_read_nth : forall M p n j,0<=j<n ->
 Znth j (rd_read M p n) 0=rd_get M(p+j).
Proof. intros;unfold rd_read;apply rd_bytes_nth;rewrite Z2Nat.id by lia;assumption. Qed.
Lemma e1_sum_rows_append : forall n m M b s col,
 e1_sum_rows M b s col (m+n)%nat=e1_sum_rows M b s col m+
 e1_sum_rows M (b+Z.of_nat m*s) s col n.
Proof. induction n as[|n IH];intros.
 - rewrite Nat.add_0_r;cbn;lia.
 - rewrite Nat.add_succ_r;cbn[e1_sum_rows];rewrite IH.
   unfold e1_row_address;rewrite Nat2Z.inj_add.
   replace(b+(Z.of_nat m+Z.of_nat n)*s+col)with(b+Z.of_nat m*s+Z.of_nat n*s+col)by ring;lia.
Qed.
Lemma e1_range_append : forall M b s col start m n,0<=m ->0<=n ->
 e1_range M b s col start (m+n)=e1_range M b s col start m+
 e1_range M b s col (start+m) n.
Proof. intros;unfold e1_range;rewrite Z2Nat.inj_add by lia.
 rewrite e1_sum_rows_append,Z2Nat.id by lia.
 replace (b+start*s+m*s) with (b+(start+m)*s) by ring;reflexivity. Qed.
Lemma e1_sum_rows_bound : forall n M b s col lo hi,
 (forall i:Z,0<=i<Z.of_nat n -> lo<=rd_get M(e1_row_address b s i col)<=hi) ->
 lo*Z.of_nat n<=e1_sum_rows M b s col n<=hi*Z.of_nat n.
Proof. induction n as[|n IH];intros M b s col lo hi H;[cbn;lia|].
 assert(Hn:lo*Z.of_nat n<=e1_sum_rows M b s col n<=hi*Z.of_nat n).
 { apply IH;intros;apply H;rewrite Nat2Z.inj_succ;lia. }
 pose proof(H(Z.of_nat n)ltac:(rewrite Nat2Z.inj_succ;lia)).
 cbn[e1_sum_rows];rewrite Nat2Z.inj_succ;nia. Qed.
Print Assumptions e1_mem_addresses.
Print Assumptions rd_read_nth.
Print Assumptions e1_range_append.
Print Assumptions e1_sum_rows_bound.
Lemma e1_range_bound : forall M b s col start count lo hi,0<=count ->
 (forall r,0<=r<count ->lo<=rd_get M(b+(start+r)*s+col)<=hi) ->
 lo*count<=e1_range M b s col start count<=hi*count.
Proof.
 intros M b s col start count lo hi Hcount Hbyte;unfold e1_range.
 pose proof(e1_sum_rows_bound (Z.to_nat count) M (b+start*s) s col lo hi)as E.
 rewrite Z2Nat.id in E by lia;apply E;intros r Hr.
 unfold e1_row_address;replace(b+start*s+r*s+col)with(b+(start+r)*s+col)by ring;apply Hbyte;assumption.
Qed.
Print Assumptions e1_range_bound.
