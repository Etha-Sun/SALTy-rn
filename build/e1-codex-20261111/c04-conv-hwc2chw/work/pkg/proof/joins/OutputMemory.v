From Coq Require Import ZArith Bool List Lia.
From C04Spec Require Import Model Memory.
From C04Join Require Import JoinModel.
From SimpleC.SL Require Import Mem SeparationLogic.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.

(* The list enumerates distinct owned addresses once. Pixel write windows may
   overlap or repeat; None remains possibly-uninitialized storage. *)
Definition C04State(A:Type):Type:=Z->option A.
Definition c04_put{A:Type}(O:C04State A)(p:Z)(v:A):C04State A:=
 fun q=>if Z.eqb q p then Some v else O q.
Fixpoint c04_cells{A:Type}(cell:Z->option A->Assertion)(W:list Z)(O:C04State A):Assertion:=
 match W with []=>emp|p::rest=>cell p(O p)**c04_cells cell rest O end.
Definition C04Output:=C04State fp32.
Definition c04_output_cell(p:Z)(v:option fp32):Assertion:=
 match v with Some x=>p # Float |-> x|None=>p # Float |->_ end.
Definition c04_output(W:list Z)(O:C04Output):Assertion:=c04_cells c04_output_cell W O.
Definition c04_output_put(O:C04Output)(p:Z)(v:fp32):C04Output:=c04_put O p v.
Definition c04_write_window(W:list Z)(p n:Z):Prop:=
 0<p /\ 0<=n /\ forall j,0<=j<n->In(p+4*j)W.
Definition c04_output_loaded(O:C04Output)(p:Z)(v:fp32):Prop:=
 match O p with Some x=>v=x|None=>True end.
Definition c04_output_loaded_lane(O:C04Output)(p j:Z)(v:fp32):Prop:=
 c04_output_loaded O(p+4*j)v.

Lemma c04_put_same:forall A(O:C04State A)p v,c04_put O p v p=Some v.
Proof. intros;unfold c04_put;rewrite Z.eqb_refl;reflexivity. Qed.
Lemma c04_put_other:forall A(O:C04State A)p q v,p<>q->c04_put O p v q=O q.
Proof. intros;unfold c04_put;destruct(Z.eqb_spec q p);[congruence|reflexivity]. Qed.
Lemma c04_cells_put_away:forall A(cell:Z->option A->Assertion)W O p v,
 ~In p W->c04_cells cell W(c04_put O p v)=c04_cells cell W O.
Proof.
 intros A cell W;induction W as[|q W IH];intros O p v H;cbn[c04_cells];[reflexivity|].
 rewrite c04_put_other by(intro E;apply H;left;congruence).
 rewrite IH by(intro Hbad;apply H;right;exact Hbad);reflexivity.
Qed.
Lemma c04_cells_pop:forall A(cell:Z->option A->Assertion)W O p,
 NoDup W->In p W->
 c04_cells cell W O --||--cell p(O p)**c04_cells cell(remove Z.eq_dec p W)O.
Proof.
 intros A cell W;induction W as[|q W IH];intros O p Hnodup Hin.
 - contradiction.
 - inversion Hnodup as[|q' W' Hq Htail];subst q' W'.
   cbn[c04_cells remove].
   destruct(Z.eq_dec p q)as[Heq|Hneq].
   + subst p;rewrite notin_remove by exact Hq;split;entailer!.
   + assert(HinW:In p W)by(destruct Hin;[congruence|assumption]).
     specialize(IH O p Htail HinW);destruct IH as[Hforward Hback].
     cbn[c04_cells];split.
     * sep_apply Hforward;entailer!.
     * sep_apply Hback;entailer!.
Qed.
Lemma c04_cells_writeback:forall A(cell:Z->option A->Assertion)W O p v,
 NoDup W->In p W->
 cell p(Some v)**c04_cells cell(remove Z.eq_dec p W)O |--
 c04_cells cell W(c04_put O p v).
Proof.
 intros A cell W O p v Hnd Hin.
 pose proof(proj2(c04_cells_pop A cell W(c04_put O p v)p Hnd Hin))as Hback.
 rewrite c04_put_same in Hback.
 rewrite c04_cells_put_away in Hback.
 - exact Hback.
 - intro Hbad;apply in_remove in Hbad;tauto.
Qed.
Lemma c04_output_writeback:forall W O p v,NoDup W->In p W->
 p # Float |-> v**c04_output(remove Z.eq_dec p W)O |--
 c04_output W(c04_output_put O p v).
Proof. intros;exact(c04_cells_writeback fp32 c04_output_cell W O p v H H0). Qed.
Lemma c04_output_forget_cell:forall p v,c04_output_cell p v |--p # Float |->_ .
Proof. intros p[v|];cbn[c04_output_cell];[apply store_float_undef_store_float|entailer!]. Qed.
Lemma c04_loaded_initialized:forall O p x v,O p=Some x->c04_output_loaded O p v->v=x.
Proof. unfold c04_output_loaded;intros;rewrite H in H0;exact H0. Qed.
Print Assumptions c04_put_same.
Print Assumptions c04_put_other.
Print Assumptions c04_cells_put_away.
Print Assumptions c04_cells_pop.
Print Assumptions c04_cells_writeback.
Print Assumptions c04_output_writeback.
Print Assumptions c04_output_forget_cell.
Print Assumptions c04_loaded_initialized.

Lemma output_model : forall W O, out_data W O = c04_output W O.
Proof. induction W; intros; [reflexivity|]. cbn [out_data c04_output c04_cells]. rewrite IHW. reflexivity. Qed.
Lemma output_lend_one : forall W O p, NoDup W -> In p W ->
 out_data W O |-- (p # Float |->_) ** c04_output (remove Z.eq_dec p W) O.
Proof.
 intros. rewrite output_model. unfold c04_output.
 sep_apply (proj1 (c04_cells_pop fp32 c04_output_cell W O p H H0)).
 sep_apply (c04_output_forget_cell p (O p)). entailer!.
Qed.
Lemma c04_nodup_remove : forall W p, NoDup W -> NoDup (remove Z.eq_dec p W).
Proof.
 intros W; induction W as [|a W IH]; intros p Hnd; simpl; [constructor|].
 inversion Hnd as [|a' W' Hnot Htail]; subst.
 destruct (Z.eq_dec p a).
 - apply IH; assumption.
 - constructor.
   + intro Hin. apply in_remove in Hin. apply Hnot. tauto.
   + apply IH; assumption.
Qed.
Lemma output_lend_two : forall W O p, NoDup W -> In p W -> In (p+4) W ->
 out_data W O |-- (p # Float |->_) ** ((p+4) # Float |->_) **
 c04_output (remove Z.eq_dec (p+4) (remove Z.eq_dec p W)) O.
Proof.
 intros W O p Hnd Hp Hnext.
 assert (Hnd':NoDup (remove Z.eq_dec p W)) by (apply c04_nodup_remove; exact Hnd).
 assert (Hin:In (p+4) (remove Z.eq_dec p W)).
 { apply in_in_remove; [lia|exact Hnext]. }
 sep_apply (output_lend_one W O p Hnd Hp).
 unfold c04_output.
 sep_apply (proj1 (c04_cells_pop fp32 c04_output_cell (remove Z.eq_dec p W) O (p+4) Hnd' Hin)).
 sep_apply (c04_output_forget_cell (p+4) (O (p+4))). entailer!.
Qed.
Print Assumptions output_model.
Print Assumptions output_lend_one.
Print Assumptions output_lend_two.
Lemma undef_array_two : forall p,
 (p # Float |->_) ** ((p+4) # Float |->_) --||-- FloatArray.undef_full p 2.
Proof.
 intros. unfold FloatArray.undef_full, store_undef_array.
 replace (Z.to_nat 2) with 2%nat by reflexivity.
 cbn [store_undef_array_rec]. unfold StoreFloatAsElement.undefstoreA.
 rewrite sizeof_float. replace (p+0*4) with p by lia.
 replace (p+(0+1)*4) with (p+4) by lia.
 split; entailer!.
Qed.
Lemma output_lend_two_array : forall W O p, NoDup W -> In p W -> In (p+4) W ->
 out_data W O |-- FloatArray.undef_full p 2 **
 c04_output (remove Z.eq_dec (p+4) (remove Z.eq_dec p W)) O.
Proof.
 intros. sep_apply (output_lend_two W O p H H0 H1).
 sep_apply (proj1 (undef_array_two p)). entailer!.
Qed.
Print Assumptions undef_array_two.
Print Assumptions output_lend_two_array.
Lemma output_return_two : forall W O p a b,
 NoDup W -> In p W -> In (p+4) W ->
 FloatArray.full p 2 [a;b] **
 c04_output (remove Z.eq_dec (p+4) (remove Z.eq_dec p W)) O |--
 out_data W (c04_output_put (c04_output_put O (p+4) b) p a).
Proof.
 intros W O p a b Hnd Hp Hnext.
 assert (Hnd':NoDup (remove Z.eq_dec p W)) by (apply c04_nodup_remove; exact Hnd).
 assert (Hin:In (p+4) (remove Z.eq_dec p W)).
 { apply in_in_remove; [lia|assumption]. }
 pose proof (cells_array [a;b] p 0) as [HF HB].
 rewrite Z.mul_0_r, Z.add_0_r, Z.add_0_l in HB.
 replace (Zlength [a;b]) with 2 in HB by reflexivity.
 change (FloatArray.full p 2 [a;b] |-- cells_at p [a;b]) in HB.
 sep_apply HB. cbn [cells_at].
 sep_apply (c04_output_writeback (remove Z.eq_dec p W) O (p+4) b Hnd' Hin).
 rewrite output_model.
 sep_apply (c04_output_writeback W (c04_output_put O (p+4) b) p a Hnd Hp).
 entailer!.
Qed.
Print Assumptions output_return_two.
Lemma owned_channel_window : forall W output hs cs channels start finish ow block lane row j,
 output_owned W output hs cs channels start finish ow ->
 0<=block -> 4*block<channels -> 0<=lane ->
 start<=row<finish -> 0<=j<ow ->
 In (c04_channel (output+hs*row+4*block*cs) cs (channels-4*block) lane+4*j) W.
Proof.
 intros W output hs cs channels start finish ow block lane row j Hown Hb Hc Hl Hr Hj.
 destruct Hown as [Hnd Hown]. unfold c04_channel.
 set (off:=Z.min lane (channels-4*block-1)).
 assert (Ho0:0<=off) by (unfold off; apply Z.min_glb; lia).
 assert (Ho1:off<=channels-4*block-1) by (unfold off; apply Z.le_min_r).
 replace (output+hs*row+4*block*cs+cs*off+4*j)
  with (output+(4*block+off)*cs+row*hs+4*j) by ring.
 apply Hown; lia.
Qed.
Print Assumptions owned_channel_window.
Definition out_loan_two W O p : Assertion :=
 “ (NoDup W /\ In p W /\ In (p+4) W) ” &&
 c04_output (remove Z.eq_dec (p+4) (remove Z.eq_dec p W)) O.
Lemma output_lend_two_framed : forall W O p,
 NoDup W -> In p W -> In (p+4) W ->
 out_data W O |-- FloatArray.undef_full p 2 ** out_loan_two W O p.
Proof.
 intros. sep_apply (output_lend_two_array W O p H H0 H1).
 unfold out_loan_two. entailer!.
Qed.
Lemma output_return_two_framed : forall W O p a b,
 out_loan_two W O p ** FloatArray.full p 2 [a;b] |--
 out_data W (c04_output_put (c04_output_put O (p+4) b) p a).
Proof.
 intros; unfold out_loan_two. Intros.
 match goal with Hyp : NoDup W /\ _ |- _ => destruct Hyp as [Hnd [Hp Hnext]] end.
 sep_apply (output_return_two W O p a b Hnd Hp Hnext). entailer!.
Qed.
Print Assumptions output_lend_two_framed.
Print Assumptions output_return_two_framed.
