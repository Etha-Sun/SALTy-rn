From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C30 Require Import Spec.
Import ListNotations.
Local Open Scope Z_scope.
Lemma c30_load_active : forall vl k m L T,
 0<=vl -> 0<=k -> k+vl<=m -> m<=Zlength L ->
 sublist 0 vl (rv_vle_u8_list vl (sublist k m L) ++ T) = sublist k (k+vl) L.
Proof.
 intros vl k m L T Hv Hk Hm HL.
 assert(Hlen: Zlength(rv_vle_u8_list vl (sublist k m L))=vl) by (apply Zlength_vle_u8;lia).
 rewrite <- Hlen at 1. rewrite sublist_app_exact1.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite Hlen, Zlength_sublist by lia; lia.
 - intros j Hj. rewrite Hlen in Hj.
   unfold rv_vle_u8_list. rewrite Znth_vgen by lia.
   rewrite !Znth_sublist by lia. reflexivity.
Qed.
Lemma c30_active_nth : forall vl k V L j,
 0<=vl -> 0<=k -> 0<=j<vl ->
 sublist 0 vl V = sublist k (k+vl) L ->
 Znth j V 0 = Znth (j+k) L 0.
Proof.
 intros vl k V L j Hv Hk Hj HE. pose proof (f_equal (fun A => Znth j A 0) HE) as E.
 change (Znth j (sublist 0 vl V) 0 = Znth j (sublist k (k+vl) L) 0) in E.
 rewrite !Znth_sublist in E by lia. replace (j+0) with j in E by lia; exact E.
Qed.
Lemma c30_rvv_store : forall vl k lo hi V L T U,
 0<=vl -> 0<=k -> k+vl<=Zlength L -> 0<=lo<=hi -> hi<=255 -> c30_bytes L ->
 sublist 0 vl V = sublist k (k+vl) L ->
 rv_vse_u8_list vl (rv_vmin_u8_list vl (rv_vmax_u8_list vl V lo ++ T) hi ++ U) =
 vgen vl (fun j => c30_clamp lo hi (Znth (j+k) L 0)).
Proof.
 intros vl k lo hi V L T U Hv Hk HL Hlo Hhi HB HE.
 apply (proj2 (list_eq_ext _ _ 0));split.
 - rewrite Zlength_vse_u8, Zlength_vgen by lia;reflexivity.
 - intros j Hj. rewrite Zlength_vse_u8 in Hj by lia.
   unfold rv_vse_u8_list. rewrite !Znth_vgen by lia.
   rewrite app_Znth1 by (unfold rv_vmin_u8_list,vmap1;rewrite Zlength_vgen by lia;lia).
   unfold rv_vmin_u8_list,vmap1. rewrite Znth_vgen by lia.
   rewrite app_Znth1 by (unfold rv_vmax_u8_list,vmap1;rewrite Zlength_vgen by lia;lia).
   unfold rv_vmax_u8_list,vmap1. rewrite Znth_vgen by lia.
   rewrite (c30_active_nth vl k V L j) by assumption || lia.
   pose proof (c30_get_range L (j+k) HB ltac:(lia)) as HR.
   unfold u8,c30_clamp.
   assert (Hl : lo mod 256 = lo) by (apply Z.mod_small;lia).
   assert (Hh : hi mod 256 = hi) by (apply Z.mod_small;lia).
   assert (Hx : Znth (j+k) L 0 mod 256 = Znth (j+k) L 0) by (apply Z.mod_small;lia).
   rewrite Hl,Hh,Hx.
   assert (HM : 0 <= Z.max (Znth (j+k) L 0) lo < 256).
   { split. - pose proof (Z.le_max_r (Znth (j+k) L 0) lo);lia.
            - apply Z.max_lub_lt;lia. }
   rewrite (Z.mod_small (Z.max (Znth (j+k) L 0) lo) 256 HM).
   rewrite (Z.max_comm (Znth (j+k) L 0) lo). apply Z.min_comm.
Qed.
