From Coq Require Import ZArith Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From VektoRvv Require Import RvvModel RvvNan.
From C28 Require Import Model Observation.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma restore_read : forall p i n L d,
  0 <= i < n ->
  ((p+i*4) # Float |-> (Znth i L d)) ** FloatArray.missing_i p i 0 n L
  |-- FloatArray.full p n L.
Proof.
  intros p i n L d Hi.
  pose proof (FloatArray.missing_i_merge_to_seg p 0 i n (Znth i L d) L Hi) as H.
  unfold StoreFloatAsElement.storeA, StoreFloatAsElement.sizeA in H.
  rewrite Z.sub_0_r, replace_Znth_Znth in H.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H.
  unfold FloatArray.full. sep_apply H. entailer!.
Qed.

Lemma expose_read : forall p i n L d,
  0 <= i < n -> FloatArray.full p n L
  |-- ((p+i*4) # Float |-> (Znth i L d)) ** FloatArray.missing_i p i 0 n L.
Proof.
  intros p i n L d Hi.
  pose proof (FloatArray.full_split_to_missing_i p i n L d Hi) as H.
  unfold StoreFloatAsElement.storeA, StoreFloatAsElement.sizeA in H.
  cbn [sizeof_front_end_type sizeof_front_end_type_of_ptr_size] in H. exact H.
Qed.

(* Caller-level facts: the comparator result is 1 because the NEON buffer is fp_eqv (nan_eqv) to the exact RVV buffer. *)
Lemma fp_eqv_zlength : forall L B n, fp_eqv L B -> Zlength B = n -> Zlength L = n.
Proof. intros L B n [H _] HB. rewrite H. exact HB. Qed.
Lemma cm_cmp_one : forall m n X Y L r, 0<=n ->
 fp_eqv L (cm_piece m 0 n n X Y) -> comparison_result n L (cm_piece m 0 n n X Y) r -> r=1.
Proof. intros m n X Y L r Hn Hf Hc. eapply comparison_result_related;[apply cm_fp_eqv_related;eassumption|exact Hc]. Qed.
Print Assumptions fp_eqv_zlength.
Print Assumptions cm_cmp_one.
