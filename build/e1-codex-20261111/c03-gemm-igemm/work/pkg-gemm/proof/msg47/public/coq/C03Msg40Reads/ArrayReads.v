From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma read_open : forall p i n L, 0<=i<n ->
 FloatArray.full p n L |--
 (p+4*i)#Float |-> (Znth i L fp32_zero) ** FloatArray.missing_i p i 0 n L.
Proof.
 intros p i n L HI.
 pose proof(FloatArray.full_split_to_missing_i p i n L fp32_zero HI)as H.
 unfold StoreFloatAsElement.storeA in H;rewrite sizeof_float in H.
 replace(p+i*4)with(p+4*i)in H by ring;exact H.
Qed.
Lemma read_close : forall p i n L, 0<=i<n ->
 (p+4*i)#Float |-> (Znth i L fp32_zero) ** FloatArray.missing_i p i 0 n L |--
 FloatArray.full p n L.
Proof.
 intros p i n L HI.
 prop_apply(FloatArray.missing_i_Zlength p i 0 n L);Intros_p HL.
 pose proof(FloatArray.missing_i_merge_to_full p i n (Znth i L fp32_zero)L HI)as H.
 unfold StoreFloatAsElement.storeA in H;rewrite sizeof_float in H.
 replace(p+i*4)with(p+4*i)in H by ring.
 rewrite replace_Znth_Znth in H by lia.
 eapply derivable1_trans;[apply derivable1_sepcon_comm|exact H].
Qed.
Print Assumptions read_open.
Print Assumptions read_close.
