(* Equivalence unit of the x8 package: the SSE2 kernel reads the over-read window nin16, the RVV target reads the prefix nin;
   the results are related on the written bytes (the result of a transpose only reads the prefix). *)
Require Import Coq.ZArith.ZArith Coq.Lists.List Coq.Strings.String Coq.micromega.Psatz.
From AUXLib Require Import int_auto Axioms Feq Idents ListLib VMap.
From SimpleC.SL Require Export Mem SeparationLogic.
Import Snaive_C_Rules64.
From VektoSpec Require Import Observation.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtOuter XtRvvStride.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope string_scope.
Local Open Scope sac.

Lemma xt_result_prefix_related : forall E IN OLD1 OLD2 bw bh is os, 1 <= E -> 1 <= bw -> 1 <= bh -> 0 <= is -> 0 <= os -> Zlength OLD1 = Zlength OLD2 ->
  xt_nin_rows bh is (E * bw) <= Zlength IN ->
  outputs_related E bw bh os (xt_result E IN OLD1 bw bh is os) (xt_result E (sublist 0 (xt_nin_rows bh is (E * bw)) IN) OLD2 bw bh is os).
Proof.
  intros E IN OLD1 OLD2 bw bh is os HE Hbw Hbh His Hos HL HIN.
  unfold outputs_related, xt_related, xt_result. rewrite !Zlength_xt_part. split; [exact HL |].
  intros k Hk Hc.
  rewrite !Znth_xt_part by lia. cbv zeta.
  unfold xt_cell in Hc. apply Bool.andb_true_iff in Hc. destruct Hc as [Hj Hi].
  assert (Hd : xt_done 1 bw 0 (xt_j bw os k) (xt_r bw os k / E) = true).
  { unfold xt_done. apply Bool.orb_true_iff. left. exact Hj. }
  rewrite Hj, Hi, Hd. cbn [andb].
  apply Z.ltb_lt in Hj. apply Z.ltb_lt in Hi.
  pose proof (xt_j_nonneg bw os k ltac:(lia) Hos) as Hj0.
  pose proof (xt_r_nonneg bw os k ltac:(lia) Hos) as Hr0.
  pose proof (Z.div_pos (xt_r bw os k) E Hr0 ltac:(lia)) as Hi0.
  pose proof (Z.mod_pos_bound (xt_r bw os k) E ltac:(lia)) as Hm.
  pose proof (xt_mono_mul (xt_r bw os k / E) (bh - 1) is His ltac:(lia)) as M1.
  pose proof (xt_mono_mul (xt_j bw os k) (bw - 1) E ltac:(lia) ltac:(lia)) as M2.
  pose proof (Z.mul_nonneg_nonneg (xt_r bw os k / E) is Hi0 His) as P1.
  pose proof (Z.mul_nonneg_nonneg (xt_j bw os k) E Hj0 ltac:(lia)) as P2.
  unfold xt_nin_rows in *.
  rewrite Znth_sublist0 by lia.
  reflexivity.
Qed.

Lemma xt_split2 : forall P N S a, 0 <= a -> a <= N -> Zlength S = N ->
  UCharArray.full P N S |-- UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a) (N - a) (sublist a N S).
Proof.
  intros P N S a Ha HaN HS.
  sep_apply (UCharArray.full_split_to_full P a N S ltac:(lia)).
  replace (P + a * sizeof(UCHAR)) with (P + a) by (rewrite sizeof_uchar; lia).
  entailer!.
Qed.

Lemma xt_last16_ge1 : forall bw, 0 <= bw -> bw <= xt_last16 1 bw.
Proof.
  intros bw H. unfold xt_last16.
  pose proof (Z.div_mod (1 * bw + 15) 16 ltac:(lia)) as D. pose proof (Z.mod_pos_bound (1 * bw + 15) 16 ltac:(lia)) as P. lia.
Qed.

Lemma xt_nin_split_facts : forall bh is bw, 1 <= bh -> 0 <= is -> 1 <= bw ->
  0 <= xt_nin_rows bh is bw /\ xt_nin_rows bh is bw <= xt_nin_rows bh is (xt_last16 1 bw).
Proof.
  intros bh is bw Hbh His Hbw. unfold xt_nin_rows.
  pose proof (xt_last16_ge1 bw ltac:(lia)). pose proof (Z.mul_nonneg_nonneg (bh - 1) is ltac:(lia) His). lia.
Qed.

Lemma xt_join2 : forall P N S a, 0 <= a -> a <= N ->
  UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a) (N - a) (sublist a N S) |-- UCharArray.full P N (sublist 0 a S ++ sublist a N S).
Proof.
  intros P N S a Ha HaN.
  replace (P + a) with (P + a * sizeof(UCHAR)) by (rewrite sizeof_uchar; lia).
  apply (UCharArray.full_merge_to_full P a N (sublist 0 a S) (sublist a N S) ltac:(lia)).
Qed.

Lemma xt_join2b : forall P N S a, 0 <= a -> a <= N -> Zlength S = N ->
  UCharArray.full P a (sublist 0 a S) ** UCharArray.full (P + a) (N - a) (sublist a N S) |-- UCharArray.full P N S.
Proof.
  intros P N S a Ha HaN HS.
  pose proof (sublist_split 0 N a S ltac:(lia) ltac:(lia)) as E.
  rewrite (sublist_self S N ltac:(lia)) in E.
  eapply derivable1_trans; [ apply xt_join2; lia | ].
  rewrite <- E. apply derivable1_refl.
Qed.

Lemma xt_result_prefix_related1 : forall IN OLD1 OLD2 bw bh is os, 1 <= bw -> 1 <= bh -> 0 <= is -> 0 <= os -> Zlength OLD1 = Zlength OLD2 ->
  xt_nin_rows bh is bw <= Zlength IN ->
  outputs_related 1 bw bh os (xt_result 1 IN OLD1 bw bh is os) (xt_result 1 (sublist 0 (xt_nin_rows bh is bw) IN) OLD2 bw bh is os).
Proof.
  intros IN OLD1 OLD2 bw bh is os Hbw Hbh His Hos HL HIN.
  pose proof (xt_result_prefix_related 1 IN OLD1 OLD2 bw bh is os ltac:(lia) Hbw Hbh His Hos HL).
  rewrite Z.mul_1_l in H. apply H. exact HIN.
Qed.
