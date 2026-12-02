(* Nonempty complete symbolic caller precondition. Exact extraction from the
   regenerated C entry is checked separately before package acceptance. *)
From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import CNotation Mem SeparationLogic FloatLib.
From C04Spec Require Import Model CounterexampleWitness.
From C04Bridge Require Import Cex.
From VektoRvv Require Import RvvModel.
From C04Witness Require Import SymbolicData HeapWitness Domains Numerical.
Import ListNotations Snaive_C_Rules64. Local Open Scope Z_scope. Local Open Scope sac.
Definition symbolic_require vmax vf t F O W input zero weights output params : Assertion :=
 “vsl_ok vmax vf” && “t=0\/t=65536\/t=131072” &&
 “F=read_map t(cex_min_addr params)(cex_max_addr params)” &&
 “input=t+4096” && “zero=t+12288” && “weights=t+8192” && “output=t+20480” && “params=4” &&
 “cex_field_distinct params” &&
 “input_domain F input zero weights params 5 5 1 0 3 4” &&
 “output_layout output 12 36 5 5 4 3” && “output_owned W output 12 36 4 0 3 3” &&
 “present F(cex_min_addr params)” && “present F(cex_max_addr params)” &&
 “bits32(get F(cex_min_addr params))=bits32(of32 lo25)” &&
 “bits32(get F(cex_max_addr params))=bits32(of32 hi25)” &&
 ro_data F ** out_data W O.
Lemma get_app_present : forall F G p,address_member p F->get(F++G)p=get F p.
Proof.
 induction F as[|[q v]F IH];intros G p H;[inversion H|].
 cbn[app get];destruct(Z.eqb_spec p q)as[->|Hne];[reflexivity|].
 apply IH;destruct H as[H|H];[cbn in H;congruence|exact H].
Qed.
Lemma get_app_absent : forall F G p,~address_member p F->get(F++G)p=get G p.
Proof.
 induction F as[|[q v]F IH];intros G p H;[reflexivity|].
 cbn[app get];destruct(Z.eqb_spec p q)as[->|Hne].
 - exfalso;apply H;left;reflexivity.
 - apply IH;intro Hp;apply H;right;exact Hp.
Qed.
Lemma field_values : forall t a b,region_free t a b->a<>b->
 present(read_map t a b)a /\ present(read_map t a b)b /\
 bits32(get(read_map t a b)a)=bits32(of32 lo25)/\
 bits32(get(read_map t a b)b)=bits32(of32 hi25).
Proof.
 intros t a b Hfree Hne;destruct(params_map_cells a b)as[Ha[Hb _]].
 destruct(params_map_get a b Hne)as[Hlo Hhi].
 assert(Houtside:forall p,p=a\/p=b->~address_member p(data_map t)).
 { intros p Hp Hmem;apply(member_app_l p(data_map t)(out_map t))in Hmem.
   apply data_range in Hmem;unfold region_free in Hfree;destruct Hp;subst;tauto. }
 assert(Hget:forall p,p=a\/p=b->get(read_map t a b)p=get(params_map a b)p).
 { intros p Hp;unfold read_map;apply get_app_absent;apply Houtside;exact Hp. }
 split;[apply address_present,member_app_r;exact Ha|].
 split;[apply address_present,member_app_r;exact Hb|].
 rewrite !Hget by auto;rewrite Hlo,Hhi;auto.
Qed.
Theorem symbolic_entry_nonempty : forall vmax vf,
 vsl_ok vmax vf->cex_field_distinct 4->
 exists t F W h,
 symbolic_require vmax vf t F initial W(t+4096)(t+12288)(t+8192)(t+20480)4 h.
Proof.
 intros vmax vf Hv Hfields.
 destruct Hfields as[Ha[Hb Hdisj]].
 pose proof(slot_free(cex_min_addr 4)(cex_max_addr 4))as[Ht Hfree].
 pose proof(symbolic_heap(cex_min_addr 4)(cex_max_addr 4)Ha Hb Hdisj)as[h Hheap].
 set(t:=slot(cex_min_addr 4)(cex_max_addr 4))in *.
 pose proof(read_input_domain t(cex_min_addr 4)(cex_max_addr 4)Ht)as Hdomain.
 pose proof(read_output_layout t Ht)as Hlayout;pose proof(read_output_owned t Ht)as Howned.
 assert(Hne:cex_min_addr 4<>cex_max_addr 4)by(unfold cex_field_separated in Hdisj;lia).
 destruct(field_values t(cex_min_addr 4)(cex_max_addr 4)Hfree Hne)as[Hpa[Hpb[Hlo Hhi]]].
 exists t,(read_map t(cex_min_addr 4)(cex_max_addr 4)),(owned t),h.
 unfold symbolic_require,andp,coq_prop.
 repeat first[assumption|reflexivity|apply conj].
Qed.
Print Assumptions field_values.
Print Assumptions symbolic_entry_nonempty.
