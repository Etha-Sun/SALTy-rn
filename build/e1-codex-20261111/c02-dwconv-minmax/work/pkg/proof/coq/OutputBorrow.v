(* Output windows are borrowed from the unique address owner; overlapping pixel
   outputs remain legal. Each store is rejoined in the source execution order. *)
From Coq Require Import ZArith List Lia Bool FunctionalExtensionality.
From Dwconv Require Export ArrayBorrow.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Fixpoint dw_remove_span_nat (W:list Z) (p:Z) (n:nat) : list Z :=
 match n with O=>W | S k=>dw_remove_span_nat (remove Z.eq_dec p W) (p+4) k end.
Definition dw_remove_span W p n := dw_remove_span_nat W p (Z.to_nat n).
Fixpoint dw_write_span (O:DwOutput) (p:Z) (L:list fp32) : DwOutput :=
 match L with []=>O | v::L=>dw_write_span (dw_output_put O p v) (p+4) L end.
Definition dw_output_loan (W:list Z) (O:DwOutput) (p n:Z) :=
 “NoDup W” && “0<=n” && “dw_write_window W p n” &&
 dw_output (dw_remove_span W p n) O.
Definition dw_output_view (W:list Z) (O:DwOutput) (p n:Z) :=
 map (fun i=>O(p+4*Z.of_nat i)) (seq 0(Z.to_nat n)).
Lemma dw_output_one_borrow : forall W O p,
 NoDup W -> In p W ->
 dw_output W O --||--
 dw_output_cell p (O p) ** dw_output (remove Z.eq_dec p W) O.
Proof. intros. apply dw_cells_pop; assumption. Qed.
Lemma dw_output_one_writeback : forall W O p v,
 NoDup W -> In p W ->
 (p # Float |-> v) ** dw_output (remove Z.eq_dec p W) O |--
 dw_output W (dw_output_put O p v).
Proof.
 intros. change (dw_output_cell p (Some v) ** dw_cells dw_output_cell (remove Z.eq_dec p W) O |-- dw_cells dw_output_cell W (dw_put O p v)).
 apply dw_cells_writeback; assumption.
Qed.
Print Assumptions dw_output_one_borrow.
Print Assumptions dw_output_one_writeback.

Lemma dw_nodup_remove : forall W p, NoDup W -> NoDup (remove Z.eq_dec p W).
Proof.
 induction W as [|q W IH];intros p H;[constructor|].
 inversion H;subst. simpl. destruct (Z.eq_dec p q);[apply IH;assumption|].
 constructor.
 - intro Hbad. apply in_remove in Hbad. tauto.
 - apply IH;assumption.
Qed.
Lemma dw_write_window_remove_tail : forall W p n,
 dw_write_window W p (Z.of_nat(S n)) ->
 dw_write_window (remove Z.eq_dec p W) (p+4) (Z.of_nat n).
Proof.
 intros W p n [Hp [Hn H]]. repeat split;try lia.
 intros i Hi. apply in_in_remove;[lia|].
 replace (p+4+4*i) with (p+4*(i+1)) by lia. apply H;lia.
Qed.
Fixpoint dw_option_span_nat (O:DwOutput) (p:Z) (n:nat) : list(option fp32) :=
 match n with Datatypes.O=>[] | S k=>O p :: dw_option_span_nat O (p+4) k end.
Lemma mixed_float_array_cons : forall p n v L,
 FloatArray.mixed_full p (n+1) (v::L) --||--
 dw_output_cell p v ** FloatArray.mixed_full (p+4) n L.
Proof.
 intros. rewrite FloatArray.mixed_full_unfold, FloatArray.mixed_seg_0_shift.
 unfold FloatArray.mixed_full,FloatArray.mixed_seg,FloatArray.mixedstoreA,store_array.
 unfold StoreFloatAsElement.storeA,StoreFloatAsElement.undefstoreA,StoreFloatAsElement.sizeA.
 rewrite sizeof_float. replace(p+0*4)with p by lia.
 replace(p+1*4)with(p+4)by lia. replace(n+1-1)with n by lia.
 destruct v;cbn[dw_output_cell];split;entailer!.
Qed.
Lemma dw_output_borrow_nat : forall n W O p,
 NoDup W -> dw_write_window W p (Z.of_nat n) ->
 dw_output W O --||--
 FloatArray.mixed_full p (Z.of_nat n) (dw_option_span_nat O p n) **
 dw_output (dw_remove_span_nat W p n) O.
Proof.
 induction n as[|n IH];intros W O p Hnd Hw;cbn[dw_option_span_nat dw_remove_span_nat].
 - rewrite FloatArray.mixed_full_empty. split;entailer!.
 - assert(Hin:In p W).
   { destruct Hw as[_ [_ H]]. replace p with(p+4*0)by lia. apply H;lia. }
   destruct(dw_output_one_borrow W O p Hnd Hin)as[Hout Hin'].
   specialize(IH (remove Z.eq_dec p W) O (p+4) (dw_nodup_remove W p Hnd)
     (dw_write_window_remove_tail W p n Hw)).
   destruct IH as[Hout' Hin''].
   replace(Z.of_nat(S n))with(Z.of_nat n+1)by lia.
   rewrite mixed_float_array_cons. split.
   + sep_apply Hout. sep_apply Hout'. entailer!.
   + sep_apply Hin''. sep_apply Hin'. entailer!.
Qed.
Lemma dw_output_borrow_undef : forall W O p n,
 NoDup W -> 0<=n -> dw_write_window W p n ->
 dw_output W O |-- FloatArray.undef_full p n ** dw_output_loan W O p n.
Proof.
 intros W O p n Hnd Hn Hw.
 pose proof(dw_output_borrow_nat (Z.to_nat n) W O p Hnd)as H.
 rewrite Z2Nat.id in H by lia. specialize(H Hw).
 unfold dw_output_loan,dw_remove_span.
 sep_apply(proj1 H). sep_apply FloatArray.mixed_full_to_undef_full. entailer!.
Qed.
Lemma dw_put_commute : forall (O:DwOutput) p q a b, p<>q ->
 dw_output_put(dw_output_put O p a)q b=dw_output_put(dw_output_put O q b)p a.
Proof.
 intros. apply functional_extensionality;intro r.
 unfold dw_output_put,dw_put. destruct(Z.eqb_spec r p), (Z.eqb_spec r q);subst;try congruence;reflexivity.
Qed.
Lemma dw_write_span_put_before : forall L (O:DwOutput) p q v, p<q ->
 dw_write_span (dw_output_put O p v) q L = dw_output_put (dw_write_span O q L) p v.
Proof.
 intros L. induction L as[|a L IH];intros O p q v H.
 - reflexivity.
 - cbn[dw_write_span]. rewrite (dw_put_commute O p q v a) by lia. apply IH. lia.
Qed.
Lemma dw_output_span_writeback_nat : forall L W O p,
 NoDup W -> dw_write_window W p (Z.of_nat(length L)) ->
 FloatArray.full p (Z.of_nat(length L)) L **
 dw_output (dw_remove_span_nat W p (length L)) O |--
 dw_output W (dw_write_span O p L).
Proof.
 intros L. induction L as[|v L IH];intros W O p Hnd Hw;cbn[length dw_write_span dw_remove_span_nat].
 - rewrite FloatArray.full_empty. entailer!.
 - assert(Hin:In p W).
   { destruct Hw as[_ [_ H]].
     assert(Hlen:0<Z.of_nat(length(v::L))).
     { change(0<Z.of_nat(S(length L))). rewrite Nat2Z.inj_succ. lia. }
     pose proof(H 0 ltac:(lia))as H0.
     replace(p+4*0)with p in H0 by lia. exact H0. }
   specialize(IH (remove Z.eq_dec p W) O (p+4) (dw_nodup_remove W p Hnd)
     (dw_write_window_remove_tail W p (length L) Hw)).
   replace(Z.of_nat(S(length L)))with(Z.of_nat(length L)+1)by lia.
   rewrite float_array_cons. sep_apply IH.
   rewrite dw_write_span_put_before by lia.
   sep_apply(dw_output_one_writeback W (dw_write_span O (p+4) L) p v Hnd Hin). entailer!.
Qed.
Lemma dw_output_span_writeback : forall W O p n L,
 NoDup W -> 0<=n -> dw_write_window W p n ->
 FloatArray.full p n L ** dw_output_loan W O p n |--
 dw_output W (dw_write_span O p L).
Proof.
 intros W O p n L Hnd Hn Hw.
 prop_apply(FloatArray.full_length p n L). Intros.
 unfold dw_output_loan,dw_remove_span. Intros.
 replace n with(Z.of_nat(length L))in * by lia.
 rewrite Nat2Z.id. apply dw_output_span_writeback_nat;assumption.
Qed.
Print Assumptions dw_output_borrow_undef.
Print Assumptions dw_output_span_writeback.

Lemma dw_output_return : forall W O p n L,
 dw_output_loan W O p n ** FloatArray.full p n L |--
 dw_output W (dw_write_span O p L).
Proof.
 intros W O p n L. unfold dw_output_loan at 1. Intros.
 prop_apply(FloatArray.full_length p n L). Intros.
 unfold dw_remove_span.
 replace n with(Z.of_nat(length L))in * by lia. rewrite Nat2Z.id.
 sep_apply(dw_output_span_writeback_nat L W O p H H1). entailer!.
Qed.
Print Assumptions dw_output_return.
