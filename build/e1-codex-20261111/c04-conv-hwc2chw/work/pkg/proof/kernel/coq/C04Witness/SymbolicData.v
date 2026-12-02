(* Symbolic field cells and three alternative numerical buffer layouts.
   Only two field cells are fixed by eval_addr_expr; buffers are chosen fresh. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model CounterexampleWitness.
From C04Bridge Require Import Cex.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope bool_scope.
Local Open Scope Z_scope.
Definition address_member (p:Z)(F:ROMap) := In p(map fst F).
Lemma address_present : forall F p,address_member p F->present F p.
Proof.
 induction F as[|[q v]F IH];intros p H;[inversion H|].
 unfold address_member in *;cbn in H;unfold present;cbn[get].
 destruct(Z.eqb_spec p q)as[->|Hne];[left;reflexivity|].
 right;apply IH;destruct H;[congruence|assumption].
Qed.
Lemma member_app_l : forall p F G,address_member p F->address_member p(F++G).
Proof. intros;unfold address_member in *;rewrite map_app;apply in_or_app;auto. Qed.
Lemma member_app_r : forall p F G,address_member p G->address_member p(F++G).
Proof. intros;unfold address_member in *;rewrite map_app;apply in_or_app;auto. Qed.
Definition add_default p (F:ROMap) :=
 if in_dec Z.eq_dec p(map fst F) then F else (p,of32 0)::F.
Lemma add_default_member : forall p F,address_member p(add_default p F).
Proof. intros;unfold add_default;destruct(in_dec Z.eq_dec p(map fst F));[exact i|left;reflexivity]. Qed.
Lemma add_default_preserves_member : forall p q F,
 address_member q F->address_member q(add_default p F).
Proof. intros;unfold add_default;destruct(in_dec Z.eq_dec p(map fst F));[exact H|right;exact H]. Qed.
Lemma add_default_get : forall p q F,address_member q F->
 get(add_default p F)q=get F q.
Proof.
 intros p q F H;unfold add_default;destruct(in_dec Z.eq_dec p(map fst F));[reflexivity|].
 cbn[get];destruct(Z.eqb_spec q p);[subst;contradiction|reflexivity].
Qed.
Lemma add_default_nodup : forall p F,NoDup(map fst F)->NoDup(map fst(add_default p F)).
Proof. intros;unfold add_default;destruct(in_dec Z.eq_dec p(map fst F));[assumption|constructor;assumption]. Qed.
Lemma add_default_valid : forall p F,isvalidptr_float p->
 Forall(fun pv=>isvalidptr_float(fst pv))F->Forall(fun pv=>isvalidptr_float(fst pv))(add_default p F).
Proof. intros;unfold add_default;destruct(in_dec Z.eq_dec p(map fst F));[assumption|constructor;assumption]. Qed.
Lemma add_default_sources : forall p q F,address_member q(add_default p F)->q=p \/ address_member q F.
Proof.
 intros p q F H;unfold add_default in H;destruct(in_dec Z.eq_dec p(map fst F));[auto|].
 change (p=q \/ In q(map fst F)) in H;intuition congruence.
Qed.
Definition params_map a b := add_default 8(add_default 4[(a,of32 lo25);(b,of32 hi25)]).
Lemma params_map_sources : forall a b p,address_member p(params_map a b)->p=a \/ p=b \/ p=4 \/ p=8.
Proof.
 intros a b p H;unfold params_map in H;apply add_default_sources in H;destruct H as[->|H];[auto|].
 apply add_default_sources in H;destruct H as[->|H];[auto|].
 change (a=p \/ b=p \/ False) in H;intuition congruence.
Qed.
Lemma params_map_cells : forall a b,
 address_member a(params_map a b)/\address_member b(params_map a b)/\
 address_member 4(params_map a b)/\address_member 8(params_map a b).
Proof.
 intros;unfold params_map;repeat split.
 - apply add_default_preserves_member,add_default_preserves_member;left;reflexivity.
 - apply add_default_preserves_member,add_default_preserves_member;right;left;reflexivity.
 - apply add_default_preserves_member,add_default_member.
 - apply add_default_member.
Qed.
Lemma params_map_get : forall a b,a<>b->
 get(params_map a b)a=of32 lo25 /\ get(params_map a b)b=of32 hi25.
Proof.
 intros a b Hne;unfold params_map;split;
 rewrite !add_default_get by (repeat apply add_default_preserves_member;unfold address_member;cbn;auto).
 - cbn[get];rewrite Z.eqb_refl;reflexivity.
 - cbn[get];assert(Hba:(b=?a)=false)by(apply Z.eqb_neq;lia);rewrite Hba,Z.eqb_refl;reflexivity.
Qed.
Lemma params_map_nodup : forall a b,a<>b->NoDup(map fst(params_map a b)).
Proof.
 intros;unfold params_map;apply add_default_nodup,add_default_nodup.
 repeat constructor;simpl;intuition congruence.
Qed.
Lemma params_map_valid : forall a b,isvalidptr_float a->isvalidptr_float b->
 Forall(fun pv=>isvalidptr_float(fst pv))(params_map a b).
Proof.
 intros a b Ha Hb;unfold params_map.
 apply add_default_valid;[vm_compute;intuition congruence|].
 apply add_default_valid;[vm_compute;intuition congruence|].
 constructor;[exact Ha|constructor;[exact Hb|constructor]].
Qed.
Definition block (base:Z)(n:nat)(value:nat->Z):ROMap :=
 map(fun i=>(base+4*Z.of_nat i,of32(value i)))(seq 0 n).
Definition input_data t :=block(t+4084)81(fun i=>if (3<=?Z.of_nat i)&&(Z.of_nat i<?78)then one else 0).
Definition zero_data t :=block(t+12276)21(fun _=>0).
Definition weights_data t :=block(t+8192)112(fun i=>packed(Z.of_nat i)).
Definition data_map t :=input_data t++zero_data t++weights_data t.
Definition read_map t a b :=data_map t++params_map a b.
Definition out_map t :=block(t+20480)36(fun _=>0).
Definition owned t :=map fst(out_map t).
Definition initial : OutState :=fun _=>Some(of32 0).
Definition in_region t p :=(t+4000<=?p)&&(p<?t+25000).
Definition region_free t a b :=~(t+4000<=a<t+25000)/\~(t+4000<=b<t+25000).
Definition slot_ok t :=t=0 \/ t=65536 \/ t=131072.
Definition slot a b :=if in_region 0 a || in_region 0 b then
 if in_region 65536 a || in_region 65536 b then 131072 else 65536 else 0.
Lemma region_true : forall t p,in_region t p=true<->t+4000<=p<t+25000.
Proof. intros;unfold in_region;rewrite Bool.andb_true_iff,Z.leb_le,Z.ltb_lt;tauto. Qed.
Lemma region_false : forall t p,in_region t p=false<->~(t+4000<=p<t+25000).
Proof. intros;rewrite <-region_true;destruct(in_region t p);intuition discriminate. Qed.
Theorem slot_free : forall a b,
 (slot a b=0 \/slot a b=65536 \/slot a b=131072)/\region_free(slot a b)a b.
Proof.
 intros a b;unfold slot.
 destruct(in_region 0 a ||in_region 0 b)eqn:H0.
 - apply Bool.orb_true_iff in H0.
   destruct(in_region 65536 a ||in_region 65536 b)eqn:H1.
   + apply Bool.orb_true_iff in H1;split;[auto|].
     unfold region_free;destruct H0 as[H0|H0],H1 as[H1|H1];
     apply region_true in H0;apply region_true in H1;split;lia.
   + apply Bool.orb_false_iff in H1;destruct H1 as[Ha Hb].
     apply region_false in Ha;apply region_false in Hb;split;[auto|exact(conj Ha Hb)].
 - apply Bool.orb_false_iff in H0;destruct H0 as[Ha Hb].
   apply region_false in Ha;apply region_false in Hb;split;[auto|exact(conj Ha Hb)].
Qed.
Lemma block_member : forall base n value i,0<=i<Z.of_nat n->
 address_member(base+4*i)(block base n value).
Proof.
 intros base n value i Hi;unfold address_member,block;rewrite map_map;apply in_map_iff.
 exists(Z.to_nat i);split;[cbn;rewrite Z2Nat.id by lia;reflexivity|apply in_seq;lia].
Qed.
Lemma block_range : forall base n value p,address_member p(block base n value)->base<=p<base+4*Z.of_nat n.
Proof.
 intros base n value p H;unfold address_member,block in H;rewrite map_map in H.
 apply in_map_iff in H;destruct H as[i[Heq Hi]];apply in_seq in Hi;change (base+4*Z.of_nat i=p) in Heq;lia.
Qed.
Lemma data_range : forall t p,address_member p(data_map t++out_map t)->t+4000<=p<t+25000.
Proof.
 intros t p H;unfold address_member in H;rewrite map_app in H;apply in_app_or in H.
 destruct H as[H|H].
 - unfold data_map in H;rewrite !map_app in H;repeat rewrite in_app_iff in H.
   destruct H as[H|[H|H]];unfold input_data,zero_data,weights_data in H;
   apply block_range in H;cbn in H;lia.
 - unfold out_map in H;apply block_range in H;cbn in H;lia.
Qed.
Print Assumptions slot_free.
Print Assumptions params_map_get.
