From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C32 Require Import Reduction.
Import ListNotations.
Local Open Scope Z_scope.

Fixpoint rs_zipadd (A B : list Z) : list Z :=
 match A,B with a::A,b::B => (a+b)::rs_zipadd A B |_,_=>[] end.
Lemma rs_zip_facts : forall A B k,
 List.length A=List.length B -> rs_bound k A -> rs_bound 255 B ->
 List.length(rs_zipadd A B)=List.length A /\
 rs_bound (k+255) (rs_zipadd A B) /\
 rs_sum(rs_zipadd A B)=rs_sum A+rs_sum B.
Proof.
 intros A;induction A as [|a A IH];intros [|b B] k HL HA HB;cbn in HL;try discriminate.
 - change (0%nat=0%nat /\ rs_bound (k+255) [] /\ 0=0+0).
   split;[reflexivity|split;[apply Forall_nil|lia]].
 - unfold rs_bound in *;inversion HA;inversion HB;subst.
   specialize (IH B k ltac:(lia) ltac:(assumption) ltac:(assumption)) as [Hlen [Hbound Hsum]].
   change (S(List.length(rs_zipadd A B))=S(List.length A) /\ rs_bound (k+255) ((a+b)::rs_zipadd A B) /\ rs_sum((a+b)::rs_zipadd A B)=rs_sum(a::A)+rs_sum(b::B)).
   split;[rewrite Hlen;reflexivity|].
   split;[apply Forall_cons;[lia|assumption]|].
   change ((a+b)+rs_sum(rs_zipadd A B)=(a+rs_sum A)+(b+rs_sum B));lia.
Qed.
Lemma rs_zip_nth : forall A B j,
 List.length A=List.length B ->
 nth j (rs_zipadd A B) 0=nth j A 0+nth j B 0.
Proof.
 intros A;induction A as [|a A IH];intros [|b B] [|j] HL;cbn in *;try discriminate;auto.
Qed.
Lemma rvv_add_plain : forall N W V k,
 0<=N -> Zlength W=N -> Zlength V=N -> k+255<65536 ->
 rs_bound k W -> rs_bound 255 V ->
 rv_vwaddu16_8_list N W V=rs_zipadd W V.
Proof.
 intros N W V k HN HW HV Hk HB HC.
 assert (HL:List.length W=List.length V) by (rewrite Zlength_correct in HW,HV;lia).
 pose proof (rs_zip_facts W V k HL HB HC) as [HL2 _].
 apply rs_list_ext.
 - unfold rv_vwaddu16_8_list;rewrite Zlength_vmap2 by lia;rewrite Zlength_correct,HL2,<-Zlength_correct;lia.
 - intros j Hj;unfold rv_vwaddu16_8_list,vmap2 in *;rewrite Zlength_vgen in Hj by lia.
   rewrite Znth_vgen by lia.
   unfold Znth;rewrite rs_zip_nth by assumption;fold (Znth j W 0) (Znth j V 0).
   pose proof (rs_bound_nth k W j HB ltac:(lia)).
   pose proof (rs_bound_nth 255 V j HC ltac:(lia)).
   unfold u8,u16;rewrite (Z.mod_small (Znth j V 0) 256) by lia;rewrite Z.mod_small by lia;reflexivity.
Qed.
Lemma rs_fold_mod : forall L seed,
 rs_mod(fold_left(fun s a=>rs_mod(s+a))L seed)=rs_mod(seed+rs_sum L).
Proof.
 intros L;induction L as [|a L IH];intros seed.
 - cbn[fold_left rs_sum];rewrite Z.add_0_r;reflexivity.
 - cbn[fold_left];rewrite IH,rs_mod_add_l.
   change (rs_mod(seed+a+rs_sum L)=rs_mod(seed+(a+rs_sum L)));f_equal;ring.
Qed.
Lemma rs_fold_u16_plain : forall L seed,
 rs_bound 65535 L ->
 fold_left(fun s a=>u32(s+u16 a))L seed=fold_left(fun s a=>rs_mod(s+a))L seed.
Proof.
 intros L seed HB;revert seed;unfold rs_bound in HB;induction HB;intros seed;cbn;auto.
 unfold u16;rewrite Z.mod_small by lia;change (u32(seed+x)) with (rs_mod(seed+x));apply IHHB.
Qed.
Lemma rvv_reduce_sum : forall N W seed,
 Zlength W=N -> rs_bound 65535 W ->
 rs_mod(rv_vwredsumu_val N W seed)=rs_mod(seed+rs_sum W).
Proof.
 intros N W seed HW HB.
 unfold rv_vwredsumu_val;rewrite sublist_self by lia.
 rewrite rs_fold_u16_plain by assumption;apply rs_fold_mod.
Qed.
Print Assumptions rvv_add_plain.
Print Assumptions rvv_reduce_sum.

Lemma rvv_load_window : forall A i n vl,
 0<=i -> 0<=vl -> i+vl<=n -> n<=Zlength A ->
 rv_vle_u8_list vl (sublist i n A)=rs_win i vl A.
Proof.
 intros A i n vl Hi HV HIN HNA;apply rs_list_ext.
 - rewrite Zlength_vle_u8 by lia;rewrite rs_win_length by lia;reflexivity.
 - intros j Hj;rewrite Zlength_vle_u8 in Hj by lia.
   unfold rv_vle_u8_list;rewrite Znth_vgen by lia.
   rewrite rs_win_sublist by lia;rewrite !Znth_sublist by lia;reflexivity.
Qed.
Lemma rvv_add_facts : forall N W V k,
 0<=N -> Zlength W=N -> Zlength V=N -> k+255<65536 ->
 rs_bound k W -> rs_bound 255 V ->
 rs_bound(k+255)(rv_vwaddu16_8_list N W V) /\
 rs_sum(rv_vwaddu16_8_list N W V)=rs_sum W+rs_sum V.
Proof.
 intros;rewrite (rvv_add_plain N W V k) by assumption.
 apply (proj2 (rs_zip_facts W V k ltac:(rewrite Zlength_correct in *;lia) H3 H4)).
Qed.
Lemma rs_bound_weaken : forall a b L, a<=b -> rs_bound a L -> rs_bound b L.
Proof.
 unfold rs_bound;intros a b L Hab H;induction H;[apply Forall_nil|apply Forall_cons;[lia|assumption]].
Qed.
Lemma rs_zero_facts : forall n k, 0<=k -> rs_bound k (repeat 0 n) /\ rs_sum(repeat 0 n)=0.
Proof.
 intros n;induction n;intros k Hk.
 - split;[apply Forall_nil|reflexivity].
 - specialize (IHn k Hk) as [HB HS];split.
   + change (Forall (fun x=>0<=x<=k)(0::repeat 0 n));apply Forall_cons;[lia|assumption].
   + change (0+rs_sum(repeat 0 n)=0);lia.
Qed.
Lemma rvv_zero16 : forall N,0<=N -> rv_vmv_v_x_u16_list N 0=repeat 0 (Z.to_nat N).
Proof.
 intros N HN;apply rs_list_ext.
 - rewrite Zlength_rv_vmv_v_x_u16_list by lia;rewrite Zlength_correct,repeat_length,Z2Nat.id by lia;reflexivity.
 - intros j Hj;rewrite Zlength_rv_vmv_v_x_u16_list in Hj by lia.
   unfold rv_vmv_v_x_u16_list;rewrite Znth_vgen by lia;rewrite Znth_repeat;reflexivity.
Qed.
Lemma rvv_vsl_small : forall N vf a, vsl_ok N vf -> 0<a<=N -> vsl_app vf a=a.
Proof.
 intros N vf a HV Ha;unfold vsl_ok in HV;specialize (HV a ltac:(lia));unfold vsetvl_rel in HV;unfold vsl_app;lia.
Qed.
Print Assumptions rvv_load_window.
Print Assumptions rvv_add_facts.
Print Assumptions rvv_vsl_small.

Lemma rvv_widen_prefix : forall vl V T,
 0<=vl -> Zlength V=vl -> rs_bound 255 V ->
 rv_vwaddu_vx16_list vl (V++T) 0=V.
Proof.
 intros vl V T HV HL HB;apply rs_list_ext.
 - unfold rv_vwaddu_vx16_list;rewrite Zlength_vmap1 by lia;symmetry;assumption.
 - intros j Hj;unfold rv_vwaddu_vx16_list,vmap1 in *;rewrite Zlength_vgen in Hj by lia.
   rewrite Znth_vgen by lia;rewrite app_Znth1 by lia.
   pose proof (rs_bound_nth 255 V j HB ltac:(lia)).
   unfold u8,u16;change ((Znth j V 0 mod 256+0) mod 65536=Znth j V 0).
   rewrite Z.add_0_r,(Z.mod_small (Znth j V 0)256) by lia;apply Z.mod_small;lia.
Qed.
Lemma rvv_reduce_prefix : forall vl W T seed,
 0<=vl -> Zlength W=vl -> rs_bound 65535 W ->
 rs_mod(rv_vwredsumu_val vl (W++T) seed)=rs_mod(seed+rs_sum W).
Proof.
 intros vl W T seed HV HL HB.
 unfold rv_vwredsumu_val;rewrite sublist_split_app_l by lia;rewrite sublist_self by lia.
 rewrite rs_fold_u16_plain by assumption;apply rs_fold_mod.
Qed.
Lemma rvv_reduce_chunks : forall Ws N seed,
 Forall (fun W=>Zlength W=N /\ rs_bound 65535 W) Ws ->
 rs_mod(fold_left(fun seed W=>rv_vwredsumu_val N W seed)Ws seed)=rs_mod(seed+rs_sum(map rs_sum Ws)).
Proof.
 intros Ws N seed H;revert seed;induction H as [|W Ws [HL HB] HT IH];intros seed.
 - change (rs_mod seed=rs_mod(seed+0));rewrite Z.add_0_r;reflexivity.
 - change (rs_mod(fold_left(fun seed W=>rv_vwredsumu_val N W seed)Ws (rv_vwredsumu_val N W seed))=rs_mod(seed+(rs_sum W+rs_sum(map rs_sum Ws)))).
   rewrite IH, <-rs_mod_add_l,(rvv_reduce_sum N W seed HL HB),rs_mod_add_l.
   f_equal;ring.
Qed.
Lemma rvv_zero32_head : forall M,0<M -> Znth 0 (rv_vmv_v_x_u32_list M 0)0=0.
Proof. intros;unfold rv_vmv_v_x_u32_list;rewrite Znth_vgen by lia;reflexivity. Qed.
Lemma rs_prefix_four : forall A i N,0<=i -> 0<=N ->
 rs_pref A(i+4*N)=rs_pref A i+rs_sum(rs_win i N A)+rs_sum(rs_win(i+N)N A)+rs_sum(rs_win(i+2*N)N A)+rs_sum(rs_win(i+3*N)N A).
Proof.
 intros A i N Hi HN.
 pose proof (rs_prefix_window A i N Hi HN).
 pose proof (rs_prefix_window A (i+N) N ltac:(lia) HN).
 pose proof (rs_prefix_window A (i+2*N) N ltac:(lia) HN).
 pose proof (rs_prefix_window A (i+3*N) N ltac:(lia) HN).
 replace (i+N+N) with (i+2*N) in * by ring;replace (i+2*N+N) with (i+3*N) in * by ring;replace (i+3*N+N) with (i+4*N) in * by ring;lia.
Qed.
Lemma rvv_reduce4_sum : forall N R0 R1 R2 R3 seed,
 Forall (fun W=>Zlength W=N /\ rs_bound 65535 W) [R0;R1;R2;R3] ->
 rs_mod(rv_vwredsumu_val N R3 (rv_vwredsumu_val N R2 (rv_vwredsumu_val N R1 (rv_vwredsumu_val N R0 seed))))=
 rs_mod(seed+rs_sum R0+rs_sum R1+rs_sum R2+rs_sum R3).
Proof.
 intros N R0 R1 R2 R3 seed HV.
 pose proof (rvv_reduce_chunks [R0;R1;R2;R3] N seed HV) as H.
 change (rs_mod(rv_vwredsumu_val N R3 (rv_vwredsumu_val N R2 (rv_vwredsumu_val N R1 (rv_vwredsumu_val N R0 seed))))=rs_mod(seed+(rs_sum R0+(rs_sum R1+(rs_sum R2+(rs_sum R3+0)))))) in H.
 rewrite H;f_equal;ring.
Qed.
Print Assumptions rvv_reduce4_sum.
