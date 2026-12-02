From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition c30_clamp (lo hi x : Z) := Z.min hi (Z.max lo x).
Definition c30_prefix (lo hi n : Z) (L : list Z) := vgen n (fun j => c30_clamp lo hi (Znth j L 0)).
Definition c30_bytes (L : list Z) := Forall (fun x => 0 <= x <= 255) L.
Lemma c30_zero : forall lo hi L, c30_prefix lo hi 0 L = nil.
Proof. reflexivity. Qed.
Lemma c30_bytes_rec : forall L x lo hi,
 store_array_rec StoreUCharAsElement.storeA x lo hi L |-- “ c30_bytes L ”.
Proof.
 intros L; induction L as [|a L IH]; intros x lo hi; cbn [store_array_rec].
 - entailer!; constructor.
 - prop_apply (IH x (lo+1) hi). Intros.
   unfold StoreUCharAsElement.storeA.
   prop_apply store_uchar_range. Intros.
   entailer!; unfold c30_bytes in *; constructor; assumption || lia.
Qed.
Lemma c30_bytes_full : forall p n L, UCharArray.full p n L |-- “ c30_bytes L ”.
Proof. intros; unfold UCharArray.full, store_array; apply c30_bytes_rec. Qed.
Lemma c30_get_range : forall L j, c30_bytes L -> 0 <= j < Zlength L -> 0 <= Znth j L 0 <= 255.
Proof.
 intros L j H HJ. unfold c30_bytes in H.
 apply (proj1 (Forall_forall _ _) H).
 unfold Znth. apply nth_In. rewrite Zlength_correct in HJ. lia.
Qed.
Lemma c30_prefix_append : forall k n lo hi L, 0<=k -> 0<=n ->
 c30_prefix lo hi k L ++ vgen n (fun j => c30_clamp lo hi (Znth (j+k) L 0)) = c30_prefix lo hi (k+n) L.
Proof.
 intros. apply (proj2 (list_eq_ext _ _ 0)); split.
 - unfold c30_prefix; rewrite Zlength_app, !Zlength_vgen by lia; lia.
 - intros j Hj. unfold c30_prefix in *. rewrite Zlength_app, !Zlength_vgen in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite Zlength_vgen by lia; lia).
     rewrite !Znth_vgen by lia; reflexivity.
   + rewrite app_Znth2 by (rewrite Zlength_vgen by lia; lia).
     rewrite Zlength_vgen by lia. rewrite !Znth_vgen by lia.
     replace (j-k+k) with j by lia; reflexivity.
Qed.
