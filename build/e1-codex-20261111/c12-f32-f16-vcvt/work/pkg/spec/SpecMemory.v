From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope. Local Open Scope sac.
Definition c12_padding : list (option fp32) := [None;None;None].
Lemma c12_input_split : forall p n F, Zlength F=n ->
 FloatArray.mixed_full p (n+3) (some_pre F 3) |--
 FloatArray.full p n F ** FloatArray.mixed_full (p+n*4) 3 c12_padding.
Proof.
 intros p n F E.
 assert (Hn:0<=n) by (rewrite <- E;apply Zlength_nonneg).
 sep_apply (FloatArray.mixed_full_split_to_mixed_full p n (n+3) (some_pre F 3) ltac:(lia)).
 cbn [StoreFloatAsElement.sizeA]. rewrite sizeof_float.
 replace (n+3-n) with 3 by lia.
 unfold some_pre. change (repeat None (Z.to_nat 3)) with c12_padding.
 assert (EL:Zlength (map (@Some fp32) F)=n) by (rewrite !Zlength_correct,length_map;rewrite Zlength_correct in E;exact E).
 assert (EH: sublist 0 n (map (@Some fp32) F ++ c12_padding)=map (@Some fp32) F) by (rewrite <- EL;apply sublist_app_exact1).
 rewrite EH.
 rewrite (sublist_split_app_r n (n+3) n (map (@Some fp32) F) c12_padding EL) by lia. replace (n-n) with 0 by lia. replace (n+3-n) with 3 by lia.
 change (sublist 0 3 c12_padding) with c12_padding.
 sep_apply FloatArray.mixed_full_to_full. cancel.
Qed.
Lemma c12_input_merge : forall p n F, Zlength F=n ->
 FloatArray.full p n F ** FloatArray.mixed_full (p+n*4) 3 c12_padding |--
 FloatArray.mixed_full p (n+3) (some_pre F 3).
Proof.
 intros p n F E;assert (Hn:0<=n) by (rewrite <- E;apply Zlength_nonneg).
 sep_apply FloatArray.full_to_mixed_full.
 replace 3 with (n+3-n) at 1 by lia.
 replace 4 with StoreFloatAsElement.sizeA by (cbn;apply sizeof_float).
 sep_apply (FloatArray.mixed_full_merge_to_mixed_full p n (n+3) (map (@Some fp32) F) c12_padding ltac:(lia)).
 unfold some_pre. change (repeat None (Z.to_nat 3)) with c12_padding. cancel.
Qed.
Print Assumptions c12_input_split.
Print Assumptions c12_input_merge.
