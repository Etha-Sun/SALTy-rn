(* Boolean certificates expose only integer addresses, not float payloads. *)
From Coq Require Import ZArith List Lia Bool.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From C04Spec Require Import Model.
From C04Witness Require Export SymbolicData.
Import ListNotations Snaive_C_Rules64. Local Open Scope Z_scope.
Fixpoint uniqueb (xs:list Z) :=match xs with
 |nil=>true|x::xs=>negb(existsb(Z.eqb x)xs)&&uniqueb xs end.
Lemma uniqueb_sound : forall xs,uniqueb xs=true->NoDup xs.
Proof.
 induction xs as[|x xs IH];intros H;[constructor|].
 cbn[uniqueb]in H;apply Bool.andb_true_iff in H;destruct H as[Hn Ht].
 constructor;[|apply IH;assumption]. intros Hin.
 apply Bool.negb_true_iff in Hn.
 assert(He:existsb(Z.eqb x)xs=true).
 { apply existsb_exists;exists x;split;[exact Hin|apply Z.eqb_refl]. }
 congruence.
Qed.
Definition validb p :=(0<=?p)&&(p+3<=?addr_max_unsigned)&&(p mod 4=?0).
Lemma validb_sound : forall p,validb p=true->isvalidptr_float p.
Proof.
 intros p H;unfold validb in H;repeat rewrite Bool.andb_true_iff in H.
 destruct H as[[Ha Hb]Hc];apply Z.leb_le in Ha;apply Z.leb_le in Hb;apply Z.eqb_eq in Hc.
 unfold isvalidptr_float,aligned_4;repeat split;lia.
Qed.
Lemma forallb_valid : forall (F:ROMap),forallb validb(map fst F)=true->Forall(fun pv=>isvalidptr_float(fst pv))F.
Proof.
 intros F H;apply Forall_forall;intros[p v]Hin;apply validb_sound.
 rewrite forallb_forall in H;apply H;apply in_map_iff;exists(p,v);auto.
Qed.
Lemma data_nodup : forall t,t=0\/t=65536\/t=131072->NoDup(map fst(data_map t++out_map t)).
Proof. intros t[ -> | [ -> | -> ]];apply uniqueb_sound;vm_compute;reflexivity. Qed.
Lemma data_valid : forall t,t=0\/t=65536\/t=131072->
 Forall(fun pv=>isvalidptr_float(fst pv))(data_map t++out_map t).
Proof. intros t[ -> | [ -> | -> ]];apply forallb_valid;vm_compute;reflexivity. Qed.
Lemma map_member : forall F p v,In(p,v)F->address_member p F.
Proof. intros;unfold address_member;apply in_map_iff;exists(p,v);auto. Qed.
Lemma nd_app_parts : forall(xs ys:list Z),NoDup(xs++ys)->
 NoDup xs /\ NoDup ys /\ (forall x,In x xs->~In x ys).
Proof.
 induction xs as[|x xs IH];intros ys H.
 - split;[constructor|split;[exact H|intros p Hp;contradiction]].
 - inversion H as[|? ? Hnot Htail];subst;destruct(IH ys Htail)as[Hx[Hy Hcross]].
   split.
   + constructor;[intro Hp;apply Hnot;apply in_or_app;auto|exact Hx].
   + split;[exact Hy|]. intros p[Hp|Hp]Hpy.
     * subst;apply Hnot;apply in_or_app;auto.
     * exact(Hcross p Hp Hpy).
Qed.
Lemma full_nodup : forall t a b,t=0\/t=65536\/t=131072->region_free t a b->a<>b->
 NoDup(map fst(read_map t a b++out_map t)).
Proof.
 intros t a b Ht Hfree Hne.
 pose proof(data_nodup t Ht)as Hnd.
 assert(Hparam:NoDup(map fst(params_map a b)))by(apply params_map_nodup;assumption).
 assert(Hdis:forall p,In p(map fst(data_map t++out_map t))->~In p(map fst(params_map a b))).
 { intros p Hd Hp;apply data_range in Hd;apply params_map_sources in Hp.
   destruct Hfree as[Ha Hb];destruct Ht as[ -> | [ -> | -> ]];destruct Hp as[->|[ -> | [ -> | -> ]]];lia. }
 rewrite map_app in Hnd;destruct(nd_app_parts _ _ Hnd)as[Hd[Ho Hcross]].
 unfold read_map;rewrite !map_app;apply NoDup_app.
 - apply NoDup_app;[exact Hd|exact Hparam|].
   intros p Hp;apply Hdis;rewrite map_app;apply in_or_app;auto.
 - exact Ho.
 - intros p Hp Hpo;apply in_app_or in Hp;destruct Hp as[Hp|Hp].
   + exact(Hcross p Hp Hpo).
   + apply(Hdis p);[rewrite map_app;apply in_or_app;auto|exact Hp].
Qed.
Lemma full_valid : forall t a b,t=0\/t=65536\/t=131072->isvalidptr_float a->isvalidptr_float b->
 Forall(fun pv=>isvalidptr_float(fst pv))(read_map t a b++out_map t).
Proof.
 intros t a b Ht Ha Hb;pose proof(data_valid t Ht)as Hd;apply Forall_app in Hd.
 destruct Hd as[Hd Ho];unfold read_map;apply Forall_app;split.
 - apply Forall_app;split;[exact Hd|apply params_map_valid;assumption].
 - exact Ho.
Qed.
Print Assumptions data_nodup.
Print Assumptions full_nodup.
Print Assumptions full_valid.
