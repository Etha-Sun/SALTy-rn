(* Clamp closure for the project's observation: exact bits, both zero, or
   both NaN. This also handles accumulator zero-sign differences. *)
From Coq Require Import ZArith Bool Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel RvvNan.
From C03Bridge Require Import DomainAudit RepairBridge ClampBridge FmaBridge RvvAccBridge.
Local Open Scope Z_scope.
Lemma observed_sym : forall a b, observed_bits a b -> observed_bits b a.
Proof. intros a b [E|[Z|N]]; [left;congruence|right;left;now rewrite andb_comm|right;right;now rewrite andb_comm]. Qed.
Lemma observed_zeros : forall a b,
  NeonLib.iszero a=true -> NeonLib.iszero b=true -> observed_bits a b.
Proof. intros a b Za Zb. right;left. now rewrite Za,Zb. Qed.
Lemma key_zero_iff : forall a, 0<=a<4294967296 ->
  (NeonLib.fkey a=0 <-> NeonLib.iszero a=true).
Proof.
  intros a Ha. unfold NeonLib.fkey,NeonLib.fsgn,NeonLib.iszero.
  destruct (Z.leb_spec 2147483648 a).
  - rewrite Z.eqb_eq. lia.
  - rewrite Z.mod_small by lia. apply iff_sym,Z.eqb_eq.
Qed.
Lemma procnan_non_nan_left : forall a a' b,
  NeonLib.isnan a=false -> NeonLib.isnan a'=false ->
  NeonLib.nl_procnan a b=NeonLib.nl_procnan a' b.
Proof. intros a a' b Na Na'. unfold NeonLib.nl_procnan,NeonLib.issnan. now rewrite Na,Na'. Qed.
Lemma procnan_left_nan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> NeonLib.isnan a=true ->
  exists r, NeonLib.nl_procnan a b=Some r /\ NeonLib.isnan r=true.
Proof.
  intros a b Ha Hb Na. destruct (NeonLib.nl_procnan a b) as [r|] eqn:P.
  - exists r. split; [reflexivity|]. destruct (procnan_result a b r Ha Hb P) as [Hr Nr].
    now rewrite nan_views by lia.
  - destruct (procnan_none_inputs a b P) as [N0 _]. congruence.
Qed.
Lemma neon_min_left_nan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> NeonLib.isnan a=true ->
  NeonLib.isnan (NeonLib.nl_fmin a b)=true.
Proof. intros a b Ha Hb Na. destruct (procnan_left_nan a b Ha Hb Na) as [r [P N]]. unfold NeonLib.nl_fmin. now rewrite P. Qed.
Lemma neon_max_left_nan : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> NeonLib.isnan a=true ->
  NeonLib.isnan (NeonLib.nl_fmax a b)=true.
Proof. intros a b Ha Hb Na. destruct (procnan_left_nan a b Ha Hb Na) as [r [P N]]. unfold NeonLib.nl_fmax. now rewrite P. Qed.
Lemma neon_min_zero_obs : forall a a' b,
  0<=a<4294967296 -> 0<=a'<4294967296 -> 0<=b<4294967296 ->
  NeonLib.iszero a=true -> NeonLib.iszero a'=true ->
  observed_bits (NeonLib.nl_fmin a b) (NeonLib.nl_fmin a' b).
Proof.
  intros a a' b Ha Ha' Hb Za Za'.
  pose proof (zero_not_nan a Ha Za) as Na. pose proof (zero_not_nan a' Ha' Za') as Na'.
  pose proof (procnan_non_nan_left a a' b Na Na') as P.
  unfold NeonLib.nl_fmin. rewrite <- P.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:Pa; [left;reflexivity|].
  rewrite (proj2 (key_zero_iff a Ha) Za),(proj2 (key_zero_iff a' Ha') Za').
  cbn. destruct (Z.ltb_spec 0 (NeonLib.fkey b)); destruct (Z.ltb_spec (NeonLib.fkey b) 0);
    try lia; try solve [left;reflexivity]; try solve [apply observed_zeros;assumption].
  assert (Zb : NeonLib.iszero b=true) by (apply (proj1 (key_zero_iff b Hb));lia).
  destruct (NeonLib.fsgn a), (NeonLib.fsgn a'); apply observed_zeros; assumption.
Qed.
Lemma neon_max_zero_obs : forall a a' b,
  0<=a<4294967296 -> 0<=a'<4294967296 -> 0<=b<4294967296 ->
  NeonLib.iszero a=true -> NeonLib.iszero a'=true ->
  observed_bits (NeonLib.nl_fmax a b) (NeonLib.nl_fmax a' b).
Proof.
  intros a a' b Ha Ha' Hb Za Za'.
  pose proof (zero_not_nan a Ha Za) as Na. pose proof (zero_not_nan a' Ha' Za') as Na'.
  pose proof (procnan_non_nan_left a a' b Na Na') as P.
  unfold NeonLib.nl_fmax. rewrite <- P.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:Pa; [left;reflexivity|].
  rewrite (proj2 (key_zero_iff a Ha) Za),(proj2 (key_zero_iff a' Ha') Za').
  cbn. destruct (Z.ltb_spec 0 (NeonLib.fkey b)); destruct (Z.ltb_spec (NeonLib.fkey b) 0);
    try lia; try solve [left;reflexivity]; try solve [apply observed_zeros;assumption].
  assert (Zb : NeonLib.iszero b=true) by (apply (proj1 (key_zero_iff b Hb));lia).
  destruct (NeonLib.fsgn a), (NeonLib.fsgn a'); apply observed_zeros; assumption.
Qed.
Theorem neon_min_observed : forall a a' b,
  0<=a<4294967296 -> 0<=a'<4294967296 -> 0<=b<4294967296 ->
  observed_bits a a' -> observed_bits (NeonLib.nl_fmin a b) (NeonLib.nl_fmin a' b).
Proof.
  intros a a' b Ha Ha' Hb [E|[Z|N]].
  - subst a'. left;reflexivity.
  - apply andb_true_iff in Z. destruct Z. now apply neon_min_zero_obs.
  - apply andb_true_iff in N. destruct N as [Na Na']. right;right.
    now rewrite (neon_min_left_nan a b Ha Hb Na),(neon_min_left_nan a' b Ha' Hb Na').
Qed.
Theorem neon_max_observed : forall a a' b,
  0<=a<4294967296 -> 0<=a'<4294967296 -> 0<=b<4294967296 ->
  observed_bits a a' -> observed_bits (NeonLib.nl_fmax a b) (NeonLib.nl_fmax a' b).
Proof.
  intros a a' b Ha Ha' Hb [E|[Z|N]].
  - subst a'. left;reflexivity.
  - apply andb_true_iff in Z. destruct Z. now apply neon_max_zero_obs.
  - apply andb_true_iff in N. destruct N as [Na Na']. right;right.
    now rewrite (neon_max_left_nan a b Ha Hb Na),(neon_max_left_nan a' b Ha' Hb Na').
Qed.
Lemma fixed_max_range : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=fixed_max a b<4294967296.
Proof.
  intros a b Ha Hb. unfold fixed_max. rewrite repaired_lane_cases by assumption.
  destruct (isnan32 a) eqn:Na; [exact Ha|]. destruct (isnan32 b) eqn:Nb; [exact Hb|].
  unfold rv_fmax. rewrite Na,Nb.
  destruct (Binary.Bcompare 24 128 (of32 a) (of32 b)) as [[| |]|];
    try destruct (sign32 a); assumption.
Qed.
Lemma fixed_clamp_range : forall a lo hi,
  0<=a<4294967296 -> 0<=lo<4294967296 -> 0<=hi<4294967296 ->
  0<=fixed_clamp a lo hi<4294967296.
Proof. intros. unfold fixed_clamp. apply fixed_max_range; [now apply fixed_min_range|assumption]. Qed.
Lemma neon_max_range : forall a b,
  0<=a<4294967296 -> 0<=b<4294967296 -> 0<=NeonLib.nl_fmax a b<4294967296.
Proof.
  intros a b Ha Hb. unfold NeonLib.nl_fmax.
  destruct (NeonLib.nl_procnan a b) as [r|] eqn:P.
  - exact (proj1 (procnan_result a b r Ha Hb P)).
  - destruct (NeonLib.fkey a <? NeonLib.fkey b), (NeonLib.fkey b <? NeonLib.fkey a),
             (NeonLib.fkey a =? 0), (NeonLib.fsgn a); assumption.
Qed.
Theorem clamp_acc_observed : forall a a' lo hi,
  0<=a<4294967296 -> 0<=a'<4294967296 -> 0<=lo<4294967296 -> 0<=hi<4294967296 ->
  observed_bits a a' ->
  observed_bits (NeonLib.nl_fmax (NeonLib.nl_fmin a hi) lo) (fixed_clamp a' lo hi).
Proof.
  intros a a' lo hi Ha Ha' Hl Hh O.
  pose proof (neon_min_range a hi Ha Hh) as Hm.
  pose proof (neon_min_range a' hi Ha' Hh) as Hm'.
  pose proof (neon_max_range (NeonLib.nl_fmin a' hi) lo Hm' Hl) as Hmax.
  pose proof (fixed_clamp_range a' lo hi Ha' Hl Hh) as Hfixed.
  eapply observed_trans with (b:=NeonLib.nl_fmax (NeonLib.nl_fmin a' hi) lo).
  - now apply neon_max_range.
  - now apply neon_max_range.
  - now apply fixed_clamp_range.
  - apply neon_max_observed; try assumption. now apply neon_min_observed.
  - destruct (clamp_bridge a' lo hi Ha' Hl Hh) as [E|[Na Nb]].
    + left;exact E.
    + right;right. rewrite (nan_views (NeonLib.nl_fmax (NeonLib.nl_fmin a' hi) lo) (proj1 Hmax)),
      (nan_views (fixed_clamp a' lo hi) (proj1 Hfixed)),Na,Nb. reflexivity.
Qed.
Print Assumptions observed_sym.
Print Assumptions neon_min_observed.
Print Assumptions neon_max_observed.
Print Assumptions fixed_clamp_range.
Print Assumptions neon_max_range.
Print Assumptions clamp_acc_observed.
