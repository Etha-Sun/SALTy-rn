(* Variable-length output loans for the original Bopt vector stores. *)
From Coq Require Import ZArith List Lia Logic.FunctionalExtensionality.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Join Require Import OutputMemory OutputBridge OutputWindowsAll.
From C04Tile Require Import GenericTileModel GenericTileWriteValues.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Fixpoint remove_span (W:list Z) (p:Z) (n:nat) :=
 match n with O=>W | S m=>remove_span (remove Z.eq_dec p W) (p+4) m end.
Definition b_output_loan W O p n : Assertion :=
 “ NoDup W /\ 0<=n /\ (forall j,0<=j<n ->In(p+4*j)W) ” &&
 c04_output (remove_span W p (Z.to_nat n)) O.
Lemma float_undef_one : forall p,(p # Float |->_) --||-- FloatArray.undef_full p 1.
Proof.
 intros;unfold FloatArray.undef_full,store_undef_array;replace(Z.to_nat 1)with 1%nat by reflexivity;cbn [store_undef_array_rec];
 unfold StoreFloatAsElement.undefstoreA;rewrite sizeof_float;replace(p+0*4)with p by lia;split;entailer!.
Qed.
Lemma float_undef_cons : forall p n,0<=n ->
 (p # Float |->_) ** FloatArray.undef_full (p+4) n |--FloatArray.undef_full p (n+1).
Proof.
 intros;sep_apply(proj1(float_undef_one p)).
 pose proof(FloatArray.undef_full_merge_to_undef_full p 1 (n+1) ltac:(lia)) as HM.
 unfold StoreFloatAsElement.sizeA in HM;rewrite sizeof_float in HM.
 replace(p+1*4)with(p+4)in HM by lia;replace(n+1-1)with n in HM by lia;sep_apply HM;entailer!.
Qed.
Lemma float_full_cons : forall p n a xs,
 FloatArray.full p (n+1) (a::xs) |--(p # Float |-> a) ** FloatArray.full (p+4) n xs.
Proof.
 intros p n a vals;sep_apply(proj1(FloatArray.full_unfold p (n+1) vals a)).
 pose proof(FloatArray.seg_to_full p 1 (n+1) vals) as HS.
 unfold StoreFloatAsElement.sizeA in HS;rewrite sizeof_float in HS.
 replace(p+1*4)with(p+4)in HS by lia;replace(n+1-1)with n in HS by lia;sep_apply HS.
 unfold StoreFloatAsElement.storeA;rewrite sizeof_float;replace(p+0*4)with p by lia;entailer!.
Qed.
Lemma span_tail_window : forall W p n,
 (forall j,0<=j<Z.of_nat(S n)->In(p+4*j)W) ->
 forall j,0<=j<Z.of_nat n ->In(p+4+4*j)(remove Z.eq_dec p W).
Proof.
 intros W p n HW j Hj;apply in_in_remove;[lia|].
 replace(p+4+4*j)with(p+4*(j+1))by ring;apply HW;lia.
Qed.
Lemma lend_span_nat : forall n W O p,
 NoDup W ->(forall j,0<=j<Z.of_nat n->In(p+4*j)W) ->
 out_data W O |-- FloatArray.undef_full p (Z.of_nat n) ** c04_output(remove_span W p n) O.
Proof.
 induction n as[|n IH];intros W O p Hnd HW.
 - cbn [remove_span Z.of_nat];rewrite FloatArray.undef_full_empty,output_model;entailer!.
 - assert(HP:In p W) by(replace p with(p+4*0)by ring;apply HW;lia).
   sep_apply(output_lend_one W O p Hnd HP).
   rewrite <- (output_model (remove Z.eq_dec p W) O).
   sep_apply(IH (remove Z.eq_dec p W) O (p+4) (c04_nodup_remove W p Hnd) (span_tail_window W p n HW)).
   replace(Z.of_nat(S n))with(Z.of_nat n+1)by lia.
   sep_apply(float_undef_cons p (Z.of_nat n) ltac:(lia));cbn [remove_span];entailer!.
Qed.
Lemma hc_put_commute : forall O p q a b,p<>q ->
 hc_output_put(hc_output_put O p a)q b=hc_output_put(hc_output_put O q b)p a.
Proof.
 intros;apply functional_extensionality;intro z;unfold hc_output_put,hc_put.
 destruct(Z.eqb_spec z p);destruct(Z.eqb_spec z q);try congruence;reflexivity.
Qed.
Lemma write_values_put_away : forall xs O p q a,
 (forall j,(j<length xs)%nat ->p<>q+4*Z.of_nat j) ->
 hc_write_values(hc_output_put O p a)q xs=hc_output_put(hc_write_values O q xs)p a.
Proof.
 intros vals;induction vals as[|v xs IH];intros O p q a HA;[reflexivity|].
 cbn [hc_write_values];rewrite hc_put_commute by(pose proof(HA 0%nat ltac:(cbn;lia));lia).
 apply IH;intros j Hj EQ;apply(HA(S j)ltac:(cbn;lia));rewrite Nat2Z.inj_succ;lia.
Qed.
Lemma return_span_nat : forall n W O p xs,
 NoDup W ->(forall j,0<=j<Z.of_nat n ->In(p+4*j)W) ->Zlength xs=Z.of_nat n ->
 FloatArray.full p (Z.of_nat n) xs ** c04_output(remove_span W p n)O |--
 out_data W(hc_write_values O p xs).
Proof.
 induction n as[|n IH];intros W O p xs Hnd HW HL.
 - destruct xs;[|rewrite Zlength_cons in HL;pose proof(Zlength_nonneg xs);lia].
   cbn [remove_span hc_write_values];rewrite FloatArray.full_empty by reflexivity;rewrite output_model;entailer!.
 - destruct xs as[|a xs];[rewrite Zlength_nil in HL;lia|].
   rewrite Zlength_cons in HL.
   assert(HP:In p W) by(replace p with(p+4*0)by ring;apply HW;lia).
   replace(Z.of_nat(S n))with(Z.of_nat n+1)by lia.
   sep_apply(float_full_cons p (Z.of_nat n) a xs);cbn [remove_span].
   sep_apply(IH (remove Z.eq_dec p W) O (p+4) xs (c04_nodup_remove W p Hnd) (span_tail_window W p n HW) ltac:(lia)).
   rewrite (output_model (remove Z.eq_dec p W) (hc_write_values O (p+4) xs)).
   sep_apply(c04_output_writeback W (hc_write_values O (p+4) xs) p a Hnd HP).
   rewrite output_model;cbn [hc_write_values].
   rewrite write_values_put_away by(intros j Hj;lia).
   entailer!.
Qed.
Lemma lend_output_span : forall W O p n,
 NoDup W ->0<=n ->(forall j,0<=j<n ->In(p+4*j)W) ->
 out_data W O |--FloatArray.undef_full p n ** b_output_loan W O p n.
Proof.
 intros;sep_apply(lend_span_nat(Z.to_nat n)W O p H ltac:(rewrite Z2Nat.id by lia;assumption)).
 rewrite Z2Nat.id by lia;unfold b_output_loan;entailer!.
Qed.
Lemma return_output_span : forall W O p n xs,Zlength xs=n ->
 b_output_loan W O p n ** FloatArray.full p n xs |--out_data W(hc_write_values O p xs).
Proof.
 intros;unfold b_output_loan;Intros.
 match goal with HX:NoDup W /\ _ |- _=>destruct HX as[Hnd[HN HW]] end.
 pose proof(return_span_nat (Z.to_nat n) W O p xs Hnd
   ltac:(rewrite Z2Nat.id by lia;exact HW)
   ltac:(rewrite Z2Nat.id by lia;exact H)) as HR.
 rewrite Z2Nat.id in HR by lia;sep_apply HR;entailer!.
Qed.
Print Assumptions lend_output_span.
Print Assumptions return_output_span.

(* The intrinsic's stored list is used verbatim. *)
From VektoRvv Require Import RvvModel.
Definition b_put_store O p n V :=hc_write_values O p (rv_vse_f32_list n V).
Lemma lend_output_window_span : forall W O p remaining n,
 output_window W p remaining ->0<=n<=remaining ->
 out_data W O |--FloatArray.undef_full p n ** b_output_loan W O p n.
Proof.
 intros W O p remaining n [Hnd HW] HN;apply lend_output_span;try tauto;try lia.
 intros;apply HW;lia.
Qed.
Lemma return_vector_span : forall W O p n V,
 b_output_loan W O p n ** FloatArray.full p n (rv_vse_f32_list n V) |--out_data W(b_put_store O p n V).
Proof.
 intros;unfold b_output_loan at 1;Intros.
 match goal with HX:NoDup W /\ _ |- _=>destruct HX as[Hnd[HN HW]] end.
 unfold b_put_store.
 pose proof(return_span_nat (Z.to_nat n) W O p (rv_vse_f32_list n V) Hnd
   ltac:(rewrite Z2Nat.id by lia;exact HW)
   ltac:(rewrite Z2Nat.id by lia;apply Zlength_vse_f32;lia)) as HR.
 rewrite Z2Nat.id in HR by lia;sep_apply HR;entailer!.
Qed.
Print Assumptions lend_output_window_span.
Print Assumptions return_vector_span.
