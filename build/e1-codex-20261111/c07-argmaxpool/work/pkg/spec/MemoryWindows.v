(* General finite-array windows; no intrinsic semantics are declared here. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition patch_cells {A : Type} (S : list A) (i k : Z) (X : list A) : list A :=
 (sublist 0 i S ++ X) ++ sublist (i+k) (Zlength S) S.
Lemma patch_cells_restore : forall A (S : list A) i k,
 0 <= i -> 0 <= k -> i+k <= Zlength S -> patch_cells S i k (sublist i (i+k) S) = S.
Proof.
 intros;unfold patch_cells. rewrite <- sublist_split by lia.
 rewrite <- sublist_split by lia. apply sublist_self;reflexivity.
Qed.
Definition float_window_frame (p n : Z) (S : list (option fp32)) (i k : Z) : Assertion :=
 FloatArray.mixed_full p i (sublist 0 i S) **
 FloatArray.mixed_full (p+(i+k)*4) (n-i-k) (sublist (i+k) n S).
Lemma float_window_take : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n ->
 FloatArray.mixed_full p n S |--
 FloatArray.mixed_full (p+i*4) k (sublist i (i+k) S) ** float_window_frame p n S i k.
Proof.
 intros p n S i k Hi Hk Hb.
 pose proof (FloatArray.mixed_full_split_to_mixed_full p (i+k) n S ltac:(lia)) as H1.
 unfold StoreFloatAsElement.sizeA in H1. change (sizeof(FLOAT)) with 4 in H1.
 sep_apply H1.
 pose proof (FloatArray.mixed_full_split_to_mixed_full p i (i+k) (sublist 0 (i+k) S) ltac:(lia)) as H2.
 unfold StoreFloatAsElement.sizeA in H2. change (sizeof(FLOAT)) with 4 in H2.
 rewrite !Zsublist_Zsublist0 in H2 by lia.
 replace (i+k-i) with k in H2 by lia. sep_apply H2.
 unfold float_window_frame. replace (n-i-k) with (n-(i+k)) by lia. entailer!.
Qed.
Lemma float_window_merge : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 FloatArray.mixed_full (p+i*4) k X ** float_window_frame p n S i k |--
 FloatArray.mixed_full p n (patch_cells S i k X).
Proof.
 intros p n S i k X Hi Hk Hb HS. unfold float_window_frame.
 pose proof (FloatArray.mixed_full_merge_to_mixed_full p i (i+k) (sublist 0 i S) X ltac:(lia)) as H1.
 unfold StoreFloatAsElement.sizeA in H1. change (sizeof(FLOAT)) with 4 in H1.
 replace (i+k-i) with k in H1 by lia. sep_apply H1.
 pose proof (FloatArray.mixed_full_merge_to_mixed_full p (i+k) n (sublist 0 i S ++ X) (sublist (i+k) n S) ltac:(lia)) as H2.
 unfold StoreFloatAsElement.sizeA in H2. change (sizeof(FLOAT)) with 4 in H2.
 replace (n-i-k) with (n-(i+k)) by lia. sep_apply H2.
 unfold patch_cells. rewrite HS. entailer!.
Qed.
Lemma float_window_restore : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 FloatArray.mixed_full (p+i*4) k (sublist i (i+k) S) ** float_window_frame p n S i k |-- FloatArray.mixed_full p n S.
Proof.
 intros. sep_apply (float_window_merge p n S i k (sublist i (i+k) S));try assumption.
 rewrite patch_cells_restore by lia. entailer!.
Qed.
Lemma float_window_overwrite : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n ->
 FloatArray.mixed_full p n S |--
 FloatArray.undef_full (p+i*4) k ** float_window_frame p n S i k.
Proof.
 intros. sep_apply (float_window_take p n S i k);try assumption.
 sep_apply (FloatArray.mixed_full_to_undef_full (p+i*4) k (sublist i (i+k) S)). entailer!.
Qed.
Lemma float_window_store : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 FloatArray.full (p+i*4) k X ** float_window_frame p n S i k |--
 FloatArray.mixed_full p n (patch_cells S i k (map (@Some fp32) X)).
Proof.
 intros. sep_apply (FloatArray.full_to_mixed_full (p+i*4) k X).
 apply float_window_merge;assumption.
Qed.
Lemma float_window_read : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> sublist i (i+k) S = map (@Some fp32) X ->
 FloatArray.mixed_full p n S |--
 FloatArray.full (p+i*4) k X ** float_window_frame p n S i k.
Proof.
 intros p n S i k X Hi Hk Hb HX.
 sep_apply (float_window_take p n S i k);try assumption.
 rewrite HX. sep_apply (FloatArray.mixed_full_to_full (p+i*4) k X). entailer!.
Qed.

Definition uint_window_frame (p n : Z) (S : list (option Z)) (i k : Z) : Assertion :=
 UIntArray.mixed_full p i (sublist 0 i S) **
 UIntArray.mixed_full (p+(i+k)*4) (n-i-k) (sublist (i+k) n S).
Lemma uint_window_take : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n ->
 UIntArray.mixed_full p n S |--
 UIntArray.mixed_full (p+i*4) k (sublist i (i+k) S) ** uint_window_frame p n S i k.
Proof.
 intros p n S i k Hi Hk Hb.
 pose proof (UIntArray.mixed_full_split_to_mixed_full p (i+k) n S ltac:(lia)) as H1.
 unfold StoreUIntAsElement.sizeA in H1. change (sizeof(UINT)) with 4 in H1.
 sep_apply H1.
 pose proof (UIntArray.mixed_full_split_to_mixed_full p i (i+k) (sublist 0 (i+k) S) ltac:(lia)) as H2.
 unfold StoreUIntAsElement.sizeA in H2. change (sizeof(UINT)) with 4 in H2.
 rewrite !Zsublist_Zsublist0 in H2 by lia.
 replace (i+k-i) with k in H2 by lia. sep_apply H2.
 unfold uint_window_frame. replace (n-i-k) with (n-(i+k)) by lia. entailer!.
Qed.
Lemma uint_window_merge : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 UIntArray.mixed_full (p+i*4) k X ** uint_window_frame p n S i k |--
 UIntArray.mixed_full p n (patch_cells S i k X).
Proof.
 intros p n S i k X Hi Hk Hb HS. unfold uint_window_frame.
 pose proof (UIntArray.mixed_full_merge_to_mixed_full p i (i+k) (sublist 0 i S) X ltac:(lia)) as H1.
 unfold StoreUIntAsElement.sizeA in H1. change (sizeof(UINT)) with 4 in H1.
 replace (i+k-i) with k in H1 by lia. sep_apply H1.
 pose proof (UIntArray.mixed_full_merge_to_mixed_full p (i+k) n (sublist 0 i S ++ X) (sublist (i+k) n S) ltac:(lia)) as H2.
 unfold StoreUIntAsElement.sizeA in H2. change (sizeof(UINT)) with 4 in H2.
 replace (n-i-k) with (n-(i+k)) by lia. sep_apply H2.
 unfold patch_cells. rewrite HS. entailer!.
Qed.
Lemma uint_window_restore : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 UIntArray.mixed_full (p+i*4) k (sublist i (i+k) S) ** uint_window_frame p n S i k |-- UIntArray.mixed_full p n S.
Proof.
 intros. sep_apply (uint_window_merge p n S i k (sublist i (i+k) S));try assumption.
 rewrite patch_cells_restore by lia. entailer!.
Qed.
Lemma uint_window_overwrite : forall p n S i k,
 0 <= i -> 0 <= k -> i+k <= n ->
 UIntArray.mixed_full p n S |--
 UIntArray.undef_full (p+i*4) k ** uint_window_frame p n S i k.
Proof.
 intros. sep_apply (uint_window_take p n S i k);try assumption.
 sep_apply (UIntArray.mixed_full_to_undef_full (p+i*4) k (sublist i (i+k) S)). entailer!.
Qed.
Lemma uint_window_store : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> Zlength S = n ->
 UIntArray.full (p+i*4) k X ** uint_window_frame p n S i k |--
 UIntArray.mixed_full p n (patch_cells S i k (map (@Some Z) X)).
Proof.
 intros. sep_apply (UIntArray.full_to_mixed_full (p+i*4) k X).
 apply uint_window_merge;assumption.
Qed.
Lemma uint_window_read : forall p n S i k X,
 0 <= i -> 0 <= k -> i+k <= n -> sublist i (i+k) S = map (@Some Z) X ->
 UIntArray.mixed_full p n S |--
 UIntArray.full (p+i*4) k X ** uint_window_frame p n S i k.
Proof.
 intros p n S i k X Hi Hk Hb HX.
 sep_apply (uint_window_take p n S i k);try assumption.
 rewrite HX. sep_apply (UIntArray.mixed_full_to_full (p+i*4) k X). entailer!.
Qed.
