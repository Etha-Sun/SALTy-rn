(* Generic finite float heaps at arbitrary valid, distinct aligned addresses.
   Byte construction reuses the checked c02 HeapWitnessBase infrastructure. *)
From Coq Require Import ZArith List Lia FunctionalExtensionality.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Import SetsClass.SetsClass. Import SetsNotation.
From C04Witness Require Export HeapBase.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac. Local Open Scope sets. Local Open Scope list_scope.
Definition hit (p q:Z) := ((p <=? q) && (q <? p+4))%bool.
Fixpoint support (F:ROMap) (q:Z) : bool :=
 match F with []=>false | (p,_)::F=>(hit p q || support F q)%bool end.
Definition fstate (F:ROMap) (M:mem) : model :=
 @ConAssertion.mk_Lstate sts (fun q=>if support F q then M q else Noperm) Sets.full ∅.
Definition disjoint_cells (p q:Z) := p+4<=q \/ q+4<=p.
Fixpoint separated (F:ROMap) : Prop :=
 match F with []=>True |(p,_)::F=>(forall q v,In(q,v)F->disjoint_cells p q) /\ separated F end.
Lemma support_member : forall F q,support F q=true ->exists p v,In(p,v)F /\ p<=q<p+4.
Proof.
 induction F as[|[p v]F IH];intros q H;[discriminate|].
 cbn[support]in H;apply Bool.orb_true_iff in H;destruct H as[H|H].
 - unfold hit in H;apply Bool.andb_true_iff in H;destruct H as[Ha Hb].
   apply Z.leb_le in Ha;apply Z.ltb_lt in Hb;exists p,v;split;[left;reflexivity|lia].
 - destruct(IH q H)as[r[w[Hin Hr]]];exists r,w;split;[right;exact Hin|exact Hr].
Qed.
Lemma separated_hit : forall p F q,
 (forall r v,In(r,v)F->disjoint_cells p r) ->hit p q=true->support F q=false.
Proof.
 intros p F q Hd Hp;destruct(support F q)eqn:HF;[|reflexivity].
 destruct(support_member F q HF)as[r[v[Hr Hq]]].
 specialize(Hd r v Hr);unfold disjoint_cells in Hd.
 unfold hit in Hp;apply Bool.andb_true_iff in Hp;destruct Hp as[Ha Hb].
 apply Z.leb_le in Ha;apply Z.ltb_lt in Hb;lia.
Qed.
Lemma finite_heap_cons : forall p v F M,
 (forall r w,In(r,w)F->disjoint_cells p r) ->
 store_float p v(stt M p(p+4))->ro_data F(fstate F M)->
 ro_data((p,v)::F)(fstate((p,v)::F)M).
Proof.
 intros p v F M Hd Hp HF;cbn[ro_data].
 exists(stt M p(p+4)),(fstate F M);split;[|split;assumption].
 clear Hp HF.
 unfold join,ConAssertion.state_join,stt,fstate;simpl.
 split;[|split].
 - intro q;unfold rng;fold(hit p q).
   pose proof(separated_hit p F q Hd)as Hdisj.
   destruct(hit p q)eqn:Hh, (support F q)eqn:Hs;simpl;try(discriminate(Hdisj eq_refl));
   destruct(M q);simpl;eauto 10.
 - unfold ConAssertion.TokenSet_join;sets_unfold;tauto.
 - unfold ConAssertion.STS_state_join;sets_unfold;tauto.
Qed.
Lemma finite_heap_nil : forall M,ro_data [](fstate [] M).
Proof.
 intros;unfold ro_data,emp,is_unit,ConAssertion.state_empty,fstate;simpl.
 repeat split;try reflexivity;try(sets_unfold;tauto).
Qed.
Fixpoint bytes_of_map (F:ROMap) : mem :=fun q=>
 match F with []=>Noperm|(p,v)::F=>
 if hit p q then value((bits_of_fp32 v/2^(8*(q-p)))mod 256)else bytes_of_map F q end.
Lemma bytes_of_member : forall F p v,
 separated F->In(p,v)F->forall i,0<=i<4->
 bytes_of_map F(p+i)=value((bits_of_fp32 v/2^(8*i))mod 256).
Proof.
 induction F as[|[q w]F IH];intros p v Hsep Hin i Hi;[contradiction|].
 destruct Hsep as[Hd Hsep];destruct Hin as[Heq|Hin].
 - inversion Heq;subst;cbn[bytes_of_map].
   assert(Hh:hit p(p+i)=true)by(unfold hit;apply Bool.andb_true_iff;split;[apply Z.leb_le|apply Z.ltb_lt];lia).
   rewrite Hh;replace(p+i-p)with i by lia;reflexivity.
 - specialize(Hd p v Hin);unfold disjoint_cells in Hd.
   cbn[bytes_of_map]. assert(Hh:hit q(p+i)=false).
   { unfold hit;apply Bool.andb_false_iff;destruct Hd;[right;apply Z.ltb_ge|left;apply Z.leb_gt];lia. }
   rewrite Hh;apply IH;assumption.
Qed.
Lemma float_addresses_disjoint : forall p q,
 isvalidptr_float p->isvalidptr_float q->p<>q->disjoint_cells p q.
Proof.
 intros p q [_ [_ Hp]][_ [_ Hq]]Hne;unfold aligned_4 in *;unfold disjoint_cells.
 pose proof(Z.div_mod p 4 ltac:(lia));pose proof(Z.div_mod q 4 ltac:(lia));lia.
Qed.
Lemma nodup_valid_separated : forall F,
 NoDup(map fst F)->Forall(fun pv=>isvalidptr_float(fst pv))F->separated F.
Proof.
 induction F as[|[p v]F IH];intros Hnd Hv;[exact I|].
 inversion Hnd as[|? ? Hnot Htail];subst;inversion Hv as[|? ? Hp HF];subst.
 split.
 - intros q w Hin;apply float_addresses_disjoint;[exact Hp| |].
   + rewrite Forall_forall in HF;exact(HF _ Hin).
   + intro Heq;subst q;apply Hnot;apply in_map_iff;exists(p,w);auto.
 - apply IH;assumption.
Qed.
Lemma finite_ro_heap : forall F M,
 separated F->(forall p v,In(p,v)F->cell M p v)->ro_data F(fstate F M).
Proof.
 induction F as[|[p v]F IH];intros M Hsep Hcells;[apply finite_heap_nil|].
 destruct Hsep as[Hd Hsep];apply finite_heap_cons;[exact Hd| |].
 - apply store_float_cell;[reflexivity|apply Hcells;left;reflexivity].
 - apply IH;[exact Hsep|intros q w Hin;apply Hcells;right;exact Hin].
Qed.
Theorem finite_ro_nonempty : forall F,
 NoDup(map fst F)->Forall(fun pv=>isvalidptr_float(fst pv))F->
 exists h:model,ro_data F h.
Proof.
 intros F Hnd Hv;pose proof(nodup_valid_separated F Hnd Hv)as Hsep.
 exists(fstate F(bytes_of_map F));apply finite_ro_heap;[exact Hsep|].
 intros p v Hin;split.
 - rewrite Forall_forall in Hv;exact(Hv _ Hin).
 - split.
   + pose proof(bits32_range v);unfold bits32 in *;lia.
   + intros i Hi;apply bytes_of_member;assumption.
Qed.
Lemma ro_data_app : forall F G,ro_data(F++G) --||-- ro_data F ** ro_data G.
Proof.
 induction F as[|[p v]F IH];intro G;cbn[app ro_data].
 - split;entailer!.
 - destruct(IH G)as[Ha Hb];split;[sep_apply Ha;entailer!|sep_apply Hb;entailer!].
Qed.
Print Assumptions finite_ro_nonempty.
Print Assumptions ro_data_app.
