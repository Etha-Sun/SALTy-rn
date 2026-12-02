From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C26 Require Import LaneBridge.
Local Open Scope Z_scope.
Definition neon_min_values (arm : Z) (n : Z) (X B : list fp32) : list fp32 :=
 vgen n (fun j => fp32_of_bits ((if Z.eqb arm 1 then nl_fmin else rv_fmin)
 (bits_of_fp32 (Znth j X (fp32_of_bits 0)))
 (bits_of_fp32 (Znth j B (fp32_of_bits 0))))).
Definition no_nan (X : list fp32) : Prop :=
 forall j, 0 <= j < Zlength X -> NeonLib.isnan (bits_of_fp32 (Znth j X (fp32_of_bits 0))) = false.
Lemma Zseq_in_bounds : forall n s j, In j (Zseq s n) -> s <= j < s + Z.of_nat n.
Proof.
 induction n; intros s j H; simpl in H; [contradiction|].
 destruct H as [<-|H]; [lia|]. specialize (IHn _ _ H). lia.
Qed.
Lemma neon_min_values_length : forall arm n X B,
 0 <= n -> Zlength (neon_min_values arm n X B) = n.
Proof. intros. unfold neon_min_values. apply Zlength_vgen; assumption. Qed.
Lemma neon_min_values_cross_isa : forall n X B,
 0 <= n -> n <= Zlength X -> n <= Zlength B -> no_nan X -> no_nan B ->
 neon_min_values 1 n X B = neon_min_values 0 n X B.
Proof.
 intros n X B Hn HX HB NX NB. unfold neon_min_values.
 unfold vgen. apply map_ext_in. intros j Hj. apply Zseq_in_bounds in Hj.
 assert (Hj' : 0 <= j < n) by lia.
 f_equal. apply (proj2 (minmax_nonnan _ _
 (NeonLib.bits32_range _) (NeonLib.bits32_range _) (NX j ltac:(lia)) (NB j ltac:(lia)))).
Qed.
Print Assumptions neon_min_values_cross_isa.

Lemma neon_min_values_nth : forall arm n X B j,
 0 <= j < n -> Znth j (neon_min_values arm n X B) (fp32_of_bits 0) =
 fp32_of_bits ((if Z.eqb arm 1 then nl_fmin else rv_fmin)
 (bits_of_fp32 (Znth j X (fp32_of_bits 0)))
 (bits_of_fp32 (Znth j B (fp32_of_bits 0)))).
Proof. intros. unfold neon_min_values. rewrite Znth_vgen by lia. reflexivity. Qed.

Lemma neon_min_values_append : forall arm k n X B,
 0 <= k -> 0 <= n -> k+n <= Zlength X -> k+n <= Zlength B ->
 neon_min_values arm k X B ++ neon_min_values arm n (sublist k (Zlength X) X) (sublist k (Zlength B) B)
 = neon_min_values arm (k+n) X B.
Proof.
 intros arm k n X B Hk Hn HX HB.
 apply (proj2 (list_eq_ext _ _ (fp32_of_bits 0))). split.
 - rewrite Zlength_app, !neon_min_values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_app, !neon_min_values_length in Hj by lia.
   destruct (Z_lt_dec j k).
   + rewrite app_Znth1 by (rewrite neon_min_values_length by lia; lia).
     rewrite !neon_min_values_nth by lia. reflexivity.
   + rewrite app_Znth2 by (rewrite neon_min_values_length by lia; lia).
     rewrite neon_min_values_length by lia. rewrite !neon_min_values_nth by lia.
     rewrite !Znth_sublist by lia. replace (j-k+k) with j by lia. reflexivity.
Qed.
Lemma vsl_app_small : forall N vf n,
 vsl_ok N vf -> 0 < n <= N -> vsl_app vf n = n.
Proof.
 intros N vf n H Hn. specialize (H n ltac:(lia)).
 unfold vsetvl_rel in H. unfold vsl_app.
 destruct H as [[? ?] | [[? [? [? ?]]] | [? ?]]]; lia.
Qed.
Lemma Znth_vgen_tail : forall A n (g : Z -> A) T j d,
 0 <= j < n -> Znth j (vgen n g ++ T) d = g j.
Proof.
 intros A n g T j d Hj. rewrite app_Znth1.
 - rewrite Znth_vgen by assumption. reflexivity.
 - rewrite Zlength_vgen by lia. assumption.
Qed.
Lemma rvv_block_values : forall vl X B Tx Tb Ty,
 0 <= vl ->
 rv_vse_f32_list vl (rv_vfmin_vv_list vl (rv_vle_f32_list vl X ++ Tx) (rv_vle_f32_list vl B ++ Tb) ++ Ty)
 = neon_min_values 0 vl X B.
Proof.
 intros vl X B Tx Tb Ty Hvl.
 apply (proj2 (list_eq_ext _ _ (fp32_of_bits 0))). split.
 - rewrite Zlength_vse_f32, neon_min_values_length by lia. reflexivity.
 - intros j Hj. rewrite Zlength_vse_f32 in Hj by lia.
   rewrite neon_min_values_nth by lia.
   unfold rv_vse_f32_list,rv_vfmin_vv_list,vmap2,rv_vle_f32_list.
   rewrite Znth_vgen by lia. repeat rewrite Znth_vgen_tail by lia. reflexivity.
Qed.
Print Assumptions neon_min_values_append.
Print Assumptions rvv_block_values.
