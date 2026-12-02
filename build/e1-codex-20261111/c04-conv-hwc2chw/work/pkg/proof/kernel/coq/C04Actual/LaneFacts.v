(* Expose the pinned lane relation without replacing its nondeterminism. *)
From Coq Require Import ZArith Bool List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Actual Require Import FmaFacts FmaPropagation.
Local Open Scope Z_scope.
Definition reg_range (X:list Z) := forall j, 0<=j<4 -> 0<=lane j X<4294967296.
Lemma fma_laneq_iff : forall A B V imm R,
 n_vfmaq_laneq_f32_rel A B V imm R <->
 Zlength R=4 /\ forall j, 0<=j<4 ->
 lane j R=nl_fma (lane j A) (lane j B) (lane imm V) \/
 lane j R=nl_fma (lane j A) (lane imm V) (lane j B).
Proof.
 intros; unfold n_vfmaq_laneq_f32_rel,relb_fma_laneq.
 rewrite andb_true_iff,Z.eqb_eq,forall_lanes_iff.
 split; intros [HL HR]; split; [exact HL| |exact HL|]; intros j Hj;
 specialize (HR j Hj); rewrite orb_true_iff,!Z.eqb_eq in *; exact HR.
Qed.
Lemma mix_reg_range : forall idx S R,
 n_vld1q_f32_mix_rel idx S R -> reg_range R.
Proof.
 intros idx S R HR j Hj; unfold n_vld1q_f32_mix_rel,relb_ld1q_mix in HR.
 rewrite andb_true_iff,forall_lanes_iff in HR; destruct HR as [_ HR].
 specialize (HR j Hj); repeat rewrite andb_true_iff in HR.
 destruct HR as [[Hlo Hhi] _].
 split; [apply Z.leb_le|apply Z.ltb_lt]; assumption.
Qed.
Lemma load_reg_range : forall W, reg_range (n_vld1q_f32 W).
Proof. intros W j Hj; unfold lane,n_vld1q_f32; rewrite Znth_ngen by lia; apply bits32_range. Qed.
Lemma mov_reg_range : forall x, reg_range (n_vmovq_n_f32 x).
Proof. intros x j Hj; unfold lane,n_vmovq_n_f32,rep; rewrite Znth_ngen by lia; apply bits32_range. Qed.
Lemma fma_laneq_range : forall A B V imm R,
 reg_range A -> reg_range B -> reg_range V -> 0<=imm<4 ->
 n_vfmaq_laneq_f32_rel A B V imm R -> reg_range R.
Proof.
 intros A B V imm R HA HB HV Hi HR j Hj.
 apply fma_laneq_iff in HR; destruct HR as [_ HR]; specialize (HR j Hj).
 destruct HR as [HE|HE]; rewrite HE; apply fma_range; auto.
Qed.
Lemma fma_laneq_observe : forall A B V imm R canonical j,
 reg_range A -> reg_range B -> reg_range V -> 0<=imm<4 -> 0<=j<4 ->
 0<=canonical<4294967296 -> bits_related (lane j A) canonical ->
 n_vfmaq_laneq_f32_rel A B V imm R ->
 bits_related (lane j R) (nl_fma canonical (lane j B) (lane imm V)).
Proof.
 intros A B V imm R canonical j HA HB HV Hi Hj HC HO HR.
 apply fma_laneq_iff in HR; destruct HR as [_ HR]; specialize (HR j Hj).
 destruct HR as [HE|HE]; rewrite HE.
 - apply fma_acc_related; auto.
 - eapply bits_related_trans; [apply fma_swap_related;auto|].
   apply fma_acc_related; auto.
Qed.
Print Assumptions fma_laneq_iff.
Print Assumptions mix_reg_range.
Print Assumptions load_reg_range.
Print Assumptions mov_reg_range.
Print Assumptions fma_laneq_range.
Print Assumptions fma_laneq_observe.
