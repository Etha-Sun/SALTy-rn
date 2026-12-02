From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
From C12 Require Import KernelModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Lemma c12_loaded_init : forall vl F T, 0<=vl ->
 c12_loaded vl vl F (rv_vle_f32_list vl F ++ T).
Proof.
 intros. unfold c12_loaded. rewrite Z.sub_diag.
 rewrite (sublist_self F (Zlength F)) by reflexivity.
 replace vl with (Zlength (rv_vle_f32_list vl F)) at 1 by (rewrite Zlength_vle_f32 by lia;reflexivity).
 apply sublist_app_exact1.
Qed.
Print Assumptions c12_loaded_init.
Lemma c12_loaded_at : forall k vl F T, 0<=vl ->
 c12_loaded (k+vl) vl F (rv_vle_f32_list vl (sublist k (Zlength F) F) ++ T).
Proof.
 intros. unfold c12_loaded.
 replace (k+vl-vl) with k by ring.
 replace vl with (Zlength (rv_vle_f32_list vl (sublist k (Zlength F) F))) at 1 by (rewrite Zlength_vle_f32 by lia;reflexivity).
 apply sublist_app_exact1.
Qed.
Lemma c12_bmap_split : forall F k i, 0<=k<=i -> i<=Zlength F ->
 c12_bmap (sublist 0 k F) ++ c12_bmap (sublist k i F) = c12_bmap (sublist 0 i F).
Proof.
 intros. unfold c12_bmap. rewrite <- map_app.
 rewrite <- (sublist_split 0 i k F) by lia. reflexivity.
Qed.
Print Assumptions c12_loaded_at.
Print Assumptions c12_bmap_split.
