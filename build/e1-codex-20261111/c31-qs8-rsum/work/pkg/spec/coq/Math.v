From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From Qs8Rsum Require Export Model.
Import ListNotations.
Local Open Scope Z_scope.
Lemma rs_sum_app : forall A B, rs_sum (A++B)=rs_sum A+rs_sum B.
Proof. intros A B; unfold rs_sum; induction A; cbn; lia. Qed.
Lemma rs_sum_bound : forall L, Forall (fun x => -128<=x<=127) L ->
 -128*Zlength L <= rs_sum L <= 127*Zlength L.
Proof.
 intros L H; unfold rs_sum; induction H; cbn [fold_right]; rewrite ?Zlength_nil, ?Zlength_cons; lia.
Qed.
Lemma rs_c004_sum_bound : forall n init total,
 rs_c004 n init -> -128*n<=total<=127*n ->
 -2147483648<=total<=2147483647 /\ -2147483648<=init+total<=2147483647.
Proof. unfold rs_c004; intros; lia. Qed.
Lemma rs_zero_wide : forall L, rs_wide L 0 (n_vmovq_n_s32 0).
Proof.
 intros; split; [reflexivity|]. unfold rs_prefix; rewrite Zsublist_nil by lia.
 reflexivity.
Qed.
Lemma rs_wide_zero : forall L n, n=0 -> rs_wide L n (n_vmovq_n_s32 0).
Proof. intros; subst; apply rs_zero_wide. Qed.
Lemma rs_narrow_zero : forall L start, rs_narrow L start 0 (n_vmovq_n_s16 0).
Proof.
 intros; unfold rs_narrow; replace (start+0) with start by lia.
 rewrite Zsublist_nil by lia. repeat split; try reflexivity.
 all: repeat constructor; cbn; lia.
Qed.
Lemma rs_w32_sum_map : forall L, w32(rs_sum(map w32 L))=w32(rs_sum L).
Proof.
 induction L; [reflexivity|].
 change(w32(w32 a+rs_sum(map w32 L))=w32(a+rs_sum L)).
 unfold w32 in *; rewrite Zplus_mod_idemp_l.
 rewrite Z.add_mod by lia; rewrite IHL; rewrite <- Z.add_mod by lia; reflexivity.
Qed.
Lemma rs_add16_mod : forall a b, w16(s16(w16 a)+b)=w16(a+b).
Proof.
 intros;unfold w16,s16;destruct(a mod 65536 <? 32768).
 - rewrite Zplus_mod_idemp_l;reflexivity.
 - replace(a mod 65536-65536+b)with((a mod 65536+b)+(-1)*65536)by ring.
   rewrite Z.mod_add by lia;rewrite Zplus_mod_idemp_l;reflexivity.
Qed.
Lemma rs_pair16_plain : forall a x y,
 0<=a<65536 -> -32768<=s16 a+x+y<32768 ->
 s16(w16(a+x+y))=s16 a+x+y.
Proof.
 intros a x y Ha H.
 replace (a+x+y) with (a+(x+y)) by ring.
 assert (E:w16 a=a) by (unfold w16; apply Z.mod_small; lia).
 rewrite <- rs_add16_mod, E.
 replace (s16 a+x+y) with (s16 a+(x+y)) by ring.
 apply s16_w16; lia.
Qed.
Print Assumptions rs_sum_bound.
Print Assumptions rs_c004_sum_bound.
Print Assumptions rs_pair16_plain.
Lemma rs_fold_left_sum : forall L a, fold_left Z.add L a = a+rs_sum L.
Proof. induction L; intros; cbn [fold_left rs_sum fold_right]; [lia|rewrite IHL; unfold rs_sum; lia]. Qed.
Lemma rs_reduce32 : forall W, Zlength W=4 ->
 n_vaddvq_s32 W=s32(w32(rs_sum W)).
Proof.
 intros W H; unfold n_vaddvq_s32.
 assert (Hlen:(length W<=4)%nat) by (rewrite Zlength_correct in H; lia).
 rewrite firstn_all2 by exact Hlen.
 rewrite rs_fold_left_sum, Z.add_0_l; reflexivity.
Qed.
Lemma rs_Forall_firstn : forall (P:Z->Prop) L n,
 Forall P L -> Forall P(firstn n L).
Proof.
 intros P L; induction L; intros [|n] H; cbn; try solve [constructor].
 inversion H; subst; constructor; auto.
Qed.
Lemma rs_Forall_skipn : forall (P:Z->Prop) L n,
 Forall P L -> Forall P(skipn n L).
Proof.
 intros P L; induction L; intros [|n] H; cbn; auto; try solve [constructor].
 inversion H; subst; auto.
Qed.
Lemma rs_Forall_sublist : forall (P:Z->Prop) L lo hi,
 Forall P L -> Forall P(sublist lo hi L).
Proof. intros; unfold sublist; apply rs_Forall_skipn; apply rs_Forall_firstn; assumption. Qed.
Lemma rs_prefix_bound : forall L n,
 0<=n<=Zlength L -> Forall(fun x=>-128<=x<=127)L ->
 -128*n<=rs_prefix L n<=127*n.
Proof.
 intros; unfold rs_prefix.
 pose proof(rs_sum_bound (sublist 0 n L) (rs_Forall_sublist _ L 0 n H0)).
 rewrite Zlength_sublist0 in H1 by lia; exact H1.
Qed.
Lemma rs_wide_result : forall L n W,
 0<=n<=Zlength L -> Forall(fun x=>-128<=x<=127)L -> n<=16777216 ->
 rs_wide L n W -> n_vaddvq_s32 W=rs_prefix L n.
Proof.
 intros L n W Hn HL Hmax [Hlen Hsum].
 rewrite rs_reduce32 by exact Hlen. rewrite Hsum.
 apply s32_w32. pose proof(rs_prefix_bound L n Hn HL); lia.
Qed.
Print Assumptions rs_wide_result.
