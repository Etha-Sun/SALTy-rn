From Coq Require Import ZArith List Lia String.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition min_values (n:Z) (X Y:list fp32):list fp32 :=
 vgen n (fun j => of32 (rv_fmin (bits32 (Znth j X (of32 0))) (bits32 (Znth j Y (of32 0))))).
Definition active (vl:Z) (V:list Z) (X:list fp32):Prop :=
 forall j, 0<=j<vl -> Znth j V 0 = bits32 (Znth j X (of32 0)).
Local Open Scope list_scope.
Lemma min_values_length : forall n X Y,0<=n -> Zlength(min_values n X Y)=n.
Proof. intros;unfold min_values;apply Zlength_vgen;auto. Qed.
Lemma active_load : forall vl lo hi X T,
 0<=lo -> 0<=vl -> lo+vl<=hi -> hi<=Zlength X ->
 active vl (rv_vle_f32_list vl (sublist lo hi X)++T) (sublist lo (lo+vl) X).
Proof.
 intros vl lo hi X T Hlo Hvl Hbound Hlen j Hj.
 unfold rv_vle_f32_list. rewrite app_Znth1 by (rewrite Zlength_vgen by lia;lia).
 rewrite Znth_vgen by lia. rewrite !Znth_sublist by lia. reflexivity.
Qed.
Lemma store_min_active : forall vl VA VB X Y T,
 0<=vl -> active vl VA X -> active vl VB Y ->
 rv_vse_f32_list vl (rv_vfmin_vv_list vl VA VB++T)=min_values vl X Y.
Proof.
 intros vl VA VB X Y T Hvl HA HB.
 apply (proj2 (list_eq_ext _ _ (of32 0)));split.
 - rewrite Zlength_vse_f32,min_values_length by lia;reflexivity.
 - intros j Hj. rewrite Zlength_vse_f32 in Hj by lia.
   unfold rv_vse_f32_list,min_values. rewrite !Znth_vgen by lia.
   rewrite app_Znth1 by (rewrite Zlength_vfmin_vv by lia;lia).
   unfold rv_vfmin_vv_list,vmap2. rewrite Znth_vgen by lia.
   rewrite HA,HB by lia. reflexivity.
Qed.
Lemma min_values_append : forall k n hi X Y,
 0<=k ->0<=n ->k+n<=hi ->hi<=Zlength X ->hi<=Zlength Y ->
 min_values k X Y++min_values n (sublist k hi X) (sublist k hi Y)=min_values (k+n) X Y.
Proof.
 intros k n hi X Y Hk Hn Hkn HX HY.
 apply (proj2(list_eq_ext _ _ (of32 0)));split.
 - rewrite Zlength_app,!min_values_length by lia;reflexivity.
 - intros j Hj. rewrite Zlength_app,!min_values_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite min_values_length by lia;lia).
     unfold min_values;rewrite !Znth_vgen by lia;reflexivity.
   + rewrite app_Znth2 by (rewrite min_values_length by lia;lia).
     rewrite min_values_length by lia.
     unfold min_values;rewrite !Znth_vgen by lia;rewrite !Znth_sublist by lia.
     replace (j-k+k) with j by lia;reflexivity.
Qed.
Print Assumptions min_values_append.
Print Assumptions store_min_active.
