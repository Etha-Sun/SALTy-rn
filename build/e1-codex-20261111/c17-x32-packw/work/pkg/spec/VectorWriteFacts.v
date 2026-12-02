From Coq Require Import ZArith List Lia Ring.
From VektoRvv Require Import RvvModel RvvArray.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvStoreFacts RvvPairVectorFacts SparseOutputLoan.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c17_contiguous_write_step : forall n p L O,
 c17_output_write_nat (S n) p L O =
 pw_output_put (c17_output_write_nat n p L O) (p+4*Z.of_nat n) (nth n L 0).
Proof.
 induction n as [|n IH]; intros p L O.
 - cbn [c17_output_write_nat]. replace (p+4*Z.of_nat 0) with p by ring.
   destruct L; [rewrite !nth_overflow by (simpl;lia)|]; reflexivity.
 - change (pw_output_put (c17_output_write_nat (S n) (p+4) (tl L) O) p (hd 0 L) =
   pw_output_put (pw_output_put (c17_output_write_nat n (p+4) (tl L) O) p (hd 0 L))
    (p+4*Z.of_nat(S n)) (nth (S n) L 0)).
   rewrite IH.
   rewrite c17_put_commute by lia.
   rewrite Nat2Z.inj_succ. replace (p+4+4*Z.of_nat n) with (p+4*Z.succ(Z.of_nat n)) by ring.
   destruct L; [rewrite !nth_overflow by (simpl;lia)|]; reflexivity.
Qed.
Lemma c17_sparse_write_step : forall n p L O,
 c17_sparse_write_nat (S n) p L O =
 pw_output_put (c17_sparse_write_nat n p L O) (p+8*Z.of_nat n) (nth n L 0).
Proof.
 induction n as [|n IH]; intros p L O.
 - cbn [c17_sparse_write_nat]. replace (p+8*Z.of_nat 0) with p by ring.
   destruct L; [rewrite !nth_overflow by (simpl;lia)|]; reflexivity.
 - change (pw_output_put (c17_sparse_write_nat (S n) (p+8) (tl L) O) p (hd 0 L) =
   pw_output_put (pw_output_put (c17_sparse_write_nat n (p+8) (tl L) O) p (hd 0 L))
    (p+8*Z.of_nat(S n)) (nth (S n) L 0)).
   rewrite IH.
   rewrite c17_put_commute by lia.
   rewrite Nat2Z.inj_succ. replace (p+8+8*Z.of_nat n) with (p+8*Z.succ(Z.of_nat n)) by ring.
   destruct L; [rewrite !nth_overflow by (simpl;lia)|]; reflexivity.
Qed.
Lemma c17_sparse_strided_nat : forall n p L O,
 c17_sparse_write_nat n p L O = pw_strided_nat n L p O.
Proof.
 induction n; intros; [reflexivity|]. rewrite c17_sparse_write_step,IHn.
 cbn [pw_strided_nat]. unfold Znth. rewrite Nat2Z.id. reflexivity.
Qed.
Lemma c17_sparse_strided : forall vl p L O,
 c17_sparse_write O p vl L = pw_strided vl L p O.
Proof. intros; apply c17_sparse_strided_nat. Qed.
Lemma c17_pair_segmented_nat : forall n p L A B O,
 (forall i, (i<n)%nat -> nth (2*i) L 0=Znth (Z.of_nat i) A 0) ->
 (forall i, (i<n)%nat -> nth (2*i+1) L 0=Znth (Z.of_nat i) B 0) ->
 c17_output_write_nat (2*n) p L O = pw_segmented_nat n A B p O.
Proof.
 induction n as [|n IH]; intros p L A B O HA HB; [reflexivity|].
 replace (2*S n)%nat with (S(S(2*n))) by lia.
 rewrite !c17_contiguous_write_step.
 assert (HA':forall i,(i<n)%nat -> nth (2*i) L 0=Znth(Z.of_nat i)A 0) by (intros;apply HA;lia).
 assert (HB':forall i,(i<n)%nat -> nth (2*i+1) L 0=Znth(Z.of_nat i)B 0) by (intros;apply HB;lia).
 rewrite (IH p L A B O HA' HB').
 cbn [pw_segmented_nat]. rewrite Nat2Z.inj_succ, Nat2Z.inj_mul.
 replace (S(2*n)) with (2*n+1)%nat by lia.
 rewrite HA,HB by lia.
 unfold pw_write_pair. f_equal; [f_equal; f_equal; lia|lia].
Qed.
Print Assumptions c17_contiguous_write_step.
Print Assumptions c17_sparse_write_step.
Print Assumptions c17_sparse_strided.
Print Assumptions c17_pair_segmented_nat.
Lemma c17_pair_segmented : forall vl p L A B O,
 0<=vl ->
 (forall j,0<=j<vl -> Znth(2*j)L 0=Znth j A 0) ->
 (forall j,0<=j<vl -> Znth(2*j+1)L 0=Znth j B 0) ->
 c17_output_write O p (2*vl) L=pw_segmented vl A B p O.
Proof.
 intros vl p L A B O Hvl HA HB. unfold c17_output_write,pw_segmented.
 rewrite Z2Nat.inj_mul by lia. change (c17_output_write_nat (2*Z.to_nat vl) p L O = pw_segmented_nat (Z.to_nat vl) A B p O).
 apply c17_pair_segmented_nat.
 - intros i Hi. specialize(HA(Z.of_nat i)ltac:(lia)). unfold Znth in HA.
   rewrite Z2Nat.inj_mul,Nat2Z.id in HA by lia.
   change(nth (2*i) L 0=nth i A 0)in HA. unfold Znth;rewrite Nat2Z.id;exact HA.
 - intros i Hi. specialize(HB(Z.of_nat i)ltac:(lia)). unfold Znth in HB.
   rewrite Z2Nat.inj_add,Z2Nat.inj_mul,Nat2Z.id in HB by lia.
   change(nth (2*i+1) L 0=nth i B 0)in HB. unfold Znth;rewrite Nat2Z.id;exact HB.
Qed.
Lemma c17_Znth_app_left : forall (A B:list Z) j,
 0<=j<Zlength A -> Znth j(A++B)0=Znth j A 0.
Proof. intros A B j H. unfold Znth. rewrite app_nth1;[reflexivity|]. rewrite Zlength_correct in H;lia. Qed.
Lemma c17_rvv_load_active : forall F a k vl T j,
 0<=j<vl -> vl<=k ->
 Znth j (rv_vle_u32_list vl (sublist 0 k (c17_input_values F a k))++T)0=
 pw_get F(a+4*j).
Proof.
 intros. unfold rv_vle_u32_list.
 rewrite c17_Znth_app_left by (rewrite Zlength_vgen by lia;lia).
 rewrite Znth_vgen by lia. rewrite Znth_sublist by lia. rewrite ?Z.add_0_l,?Z.add_0_r.
 rewrite c17_input_values_reference by lia. apply pw_read_values_nth;lia.
Qed.
Lemma c17_rvv_sparse_store : forall F a k vl T p O,
 0<=vl<=k ->
 c17_sparse_write O p vl (rv_vse_u32_list vl (rv_vle_u32_list vl (sublist 0 k (c17_input_values F a k))++T))=
 pw_odd_run vl F a p O.
Proof.
 intros. rewrite c17_sparse_strided.
 apply pw_strided_matches; [lia|]. intros j Hj.
 unfold rv_vse_u32_list. rewrite Znth_vgen by lia. apply c17_rvv_load_active;lia.
Qed.
Print Assumptions c17_pair_segmented.
Print Assumptions c17_rvv_load_active.
Print Assumptions c17_rvv_sparse_store.
Lemma c17_rvv_pair_write_values : forall N vl T A B p O,
 0<N -> 0<=vl<=N -> Zlength T=2*N ->
 c17_output_write O p (2*vl)
 (rv_vsseg_list 2 N vl (rv_vset_list N 1 (rv_vset_list N 0 T A) B))=
 pw_segmented vl A B p O.
Proof.
 intros N vl T A B p O HN Hvl HT. apply c17_pair_segmented;[lia| |].
 - intros;exact(proj1(c17_rvv_pair_store_lanes N vl T A B j HN Hvl HT H)).
 - intros;exact(proj2(c17_rvv_pair_store_lanes N vl T A B j HN Hvl HT H)).
Qed.
Lemma c17_rvv_pair_store : forall N vl F a b k Ta Tb T p O,
 0<N -> 0<=vl<=N ->vl<=k -> Zlength T=2*N ->
 let A:=rv_vle_u32_list vl(sublist 0 k(c17_input_values F a k))++Ta in
 let B:=rv_vle_u32_list vl(sublist 0 k(c17_input_values F b k))++Tb in
 c17_output_write O p (2*vl)
 (rv_vsseg_list 2 N vl (rv_vset_list N 1 (rv_vset_list N 0 T A) B))=
 pw_pair_run vl F a b p O.
Proof.
 intros N vl F a b k Ta Tb T p O HN Hvl Hk HT. cbv zeta.
 rewrite c17_rvv_pair_write_values by assumption.
 apply pw_segmented_matches;[lia| |];intros;apply c17_rvv_load_active;lia.
Qed.
Lemma c17_rvv_bias_store : forall F a n T p O,2<=n ->
 c17_output_write O p 2(rv_vse_u32_list 2(rv_vle_u32_list 2(sublist 0 n(c17_input_values F a n))++T))=
 pw_write_pair O p(pw_get F a)(pw_get F(a+4)).
Proof.
 intros. rewrite c17_store_two.
 rewrite !c17_rvv_load_active by lia.
 replace (a+4*0)with a by ring. replace(a+4*1)with(a+4)by ring.
 apply c17_write_two.
Qed.
Print Assumptions c17_rvv_pair_write_values.
Print Assumptions c17_rvv_pair_store.
Print Assumptions c17_rvv_bias_store.
Lemma c17_rvv_load_active_offset : forall F a k off vl T j,
 0<=off ->0<=j<vl ->off+vl<=k ->
 Znth j(rv_vle_u32_list vl(sublist off k(c17_input_values F a k))++T)0=
 pw_get F(a+4*(off+j)).
Proof.
 intros. unfold rv_vle_u32_list.
 rewrite c17_Znth_app_left by(rewrite Zlength_vgen by lia;lia).
 rewrite Znth_vgen by lia. rewrite Znth_sublist by lia.
 rewrite c17_input_values_reference by lia.
 rewrite pw_read_values_nth by lia. f_equal;ring.
Qed.
Lemma c17_rvv_bias_store_offset : forall F a n off T p O,
 0<=off ->off+2<=n ->
 c17_output_write O p 2(rv_vse_u32_list 2(rv_vle_u32_list 2(sublist off n(c17_input_values F a n))++T))=
 pw_write_pair O p(pw_get F(a+4*off))(pw_get F(a+4*off+4)).
Proof.
 intros. rewrite c17_store_two.
 rewrite !c17_rvv_load_active_offset by lia.
 replace(a+4*(off+0))with(a+4*off)by ring.
 replace(a+4*(off+1))with(a+4*off+4)by ring. apply c17_write_two.
Qed.
Print Assumptions c17_rvv_load_active_offset.
Print Assumptions c17_rvv_bias_store_offset.
Lemma c17_store_one : forall V,rv_vse_u32_list 1 V=[Znth 0 V 0].
Proof. reflexivity. Qed.
Lemma c17_rvv_bias_one : forall F a n T p O,1<=n ->
 c17_output_write O p 1(rv_vse_u32_list 1(rv_vle_u32_list 1(sublist 0 n(c17_input_values F a n))++T))=
 pw_output_put O p(pw_get F a).
Proof.
 intros. rewrite c17_store_one,c17_rvv_load_active by lia.
 replace(a+4*0)with a by ring. apply c17_write_one.
Qed.
Print Assumptions c17_rvv_bias_one.
