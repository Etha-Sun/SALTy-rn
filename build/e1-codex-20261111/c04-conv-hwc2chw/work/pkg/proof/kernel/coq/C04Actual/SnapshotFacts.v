(* Array snapshots preserve observations at distinct addresses. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From C04Spec Require Import Model Memory.
Import ListNotations.
Local Open Scope Z_scope.
Lemma get_pop_away : forall F p q, p<>q -> get (pop F p) q=get F q.
Proof.
 induction F as [|[a v] F IH]; intros p q Hpq; cbn [pop get]; [reflexivity|].
 destruct (Z.eqb_spec p a) as [He|He].
 - subst a; assert (Hq:Z.eqb q p=false) by (apply Z.eqb_neq;lia).
   cbn [get]; rewrite Hq; reflexivity.
 - cbn [get]; destruct (Z.eqb q a); [reflexivity|apply IH;assumption].
Qed.
Lemma nth_snapshot_n : forall n F p i, (i<n)%nat ->
 nth i (snapshot_n F p n) fp32_zero = get F (p+4*Z.of_nat i).
Proof.
 induction n as [|n IH]; intros F p i Hi; [lia|].
 destruct i as [|i].
 - cbn [snapshot_n nth Z.of_nat]; f_equal; ring.
 - cbn [snapshot_n nth].
   rewrite IH by lia.
   rewrite get_pop_away by lia.
   f_equal; rewrite Nat2Z.inj_succ; ring.
Qed.
Print Assumptions get_pop_away.
Print Assumptions nth_snapshot_n.

Lemma Znth_snapshot : forall F p n i, 0<=n -> 0<=i<n ->
 Znth i (snapshot F p n) fp32_zero=get F (p+4*i).
Proof.
 intros F p n i Hn Hi; unfold snapshot,Znth.
 rewrite nth_snapshot_n by lia.
 rewrite Z2Nat.id by lia; reflexivity.
Qed.
Lemma Zlength_snapshot : forall F p n, 0<=n -> Zlength (snapshot F p n)=n.
Proof. intros; unfold snapshot; rewrite Zlength_correct,snapshot_length; apply Z2Nat.id;assumption. Qed.
Lemma mix_snapshot_lane : forall F p n idx R j,
 0<=n -> 0<=idx -> idx+4<=n -> 0<=j<4 ->
 n_vld1q_f32_mix_rel idx (some_all (snapshot F p n)) R ->
 lane j R=bits32 (get F (p+4*(idx+j))).
Proof.
 intros F p n idx R j Hn Hidx Hbound Hj HR.
 pose proof (ld1q_f32_mix_implies_old idx (snapshot F p n) R Hidx ltac:(rewrite Zlength_snapshot;lia) HR) as HE.
 rewrite HE; unfold lane,n_vld1q_f32.
 rewrite Znth_ngen by lia.
 unfold win_get; rewrite Znth_sublist by lia.
 change (bits32 (Znth (j+idx) (snapshot F p n) fp32_zero)=bits32 (get F (p+4*(idx+j)))).
 rewrite Znth_snapshot by lia; f_equal; f_equal;ring.
Qed.
Print Assumptions Znth_snapshot.
Print Assumptions Zlength_snapshot.
Print Assumptions mix_snapshot_lane.
