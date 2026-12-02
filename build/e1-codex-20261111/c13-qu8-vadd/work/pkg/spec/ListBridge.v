From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized.
Local Open Scope Z_scope.

Lemma c13_list_ext : forall (A B:list Z), Zlength A=Zlength B ->
 (forall j, 0<=j<Zlength A -> Znth j A 0=Znth j B 0) -> A=B.
Proof.
 intros A B Hlen Hnth. apply (list_eq_nth Z A B 0).
 - rewrite !Zlength_correct in Hlen. lia.
 - intros j Hj. specialize (Hnth (Z.of_nat j)).
   rewrite Zlength_correct in Hnth. unfold Znth in Hnth.
   rewrite !Nat2Z.id in Hnth. apply Hnth. lia.
Qed.
Lemma c13_vgen_app : forall k n (f:Z->Z), 0<=k -> 0<=n ->
 vgen k f ++ vgen n (fun j=>f(k+j))=vgen (k+n) f.
Proof.
 intros k n f Hk Hn. apply c13_list_ext.
 - rewrite Zlength_app, !Zlength_vgen by lia. lia.
 - intros j Hj. rewrite Zlength_app, !Zlength_vgen in Hj by lia.
   destruct (Z_lt_ge_dec j k).
   + rewrite app_Znth1 by (rewrite Zlength_vgen by lia; lia).
     rewrite !Znth_vgen by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite Zlength_vgen by lia; lia).
     rewrite Zlength_vgen by lia. rewrite !Znth_vgen by lia.
     f_equal. lia.
Qed.
Lemma c13_values_length : forall n az bz ma mb sh oz lo hi A B,
 0<=n -> Zlength(c13_values n az bz ma mb sh oz lo hi A B)=n.
Proof. intros. unfold c13_values. apply Zlength_vgen; lia. Qed.
Lemma c13_values_lane : forall n az bz ma mb sh oz lo hi A B j,
 0<=j<n -> Znth j (c13_values n az bz ma mb sh oz lo hi A B) 0
 =c13_lane az bz ma mb sh oz lo hi (Znth j A 0) (Znth j B 0).
Proof.
 intros n az bz ma mb sh oz lo hi A B j H.
 exact (Znth_vgen n (fun k => c13_lane az bz ma mb sh oz lo hi
   (Znth k A 0) (Znth k B 0)) j 0 H).
Qed.
Lemma c13_bytes_lane : forall A j, Forall (fun x=>0<=x<=255) A ->
 0<=j<Zlength A -> 0<=Znth j A 0<=255.
Proof.
 intros A j H Hj. rewrite Forall_forall in H. apply H.
 unfold Znth. apply nth_In. rewrite Zlength_correct in Hj. lia.
Qed.
Print Assumptions c13_list_ext.
Print Assumptions c13_vgen_app.
Print Assumptions c13_values_length.
Print Assumptions c13_values_lane.
Print Assumptions c13_bytes_lane.
