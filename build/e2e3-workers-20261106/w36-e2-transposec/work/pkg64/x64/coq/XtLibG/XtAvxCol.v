(* Word / byte level facts of the AVX 4x4 register network (E = 8): lane k of the result register v0_c is lane c of row register X_k. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib Axioms.
From XtLib Require Import XtBaseE XtDefs XtLemmas XtRvvLane XtX86 XtX86Net XtX86Col.
From X86Lib Require Import X86Base X86Lib.
From XtLibG Require Import XtAvx.
Import ListNotations.
Local Open Scope Z_scope.

(* the lane k word t of the network output *)
Lemma xt_net_word : forall X0 X1 X2 X3 c k t, 0 <= c < 4 -> 0 <= k < 4 -> 0 <= t < 2 ->
  Zlength X0 = 8 -> Zlength X1 = 8 -> Zlength X2 = 8 -> Zlength X3 = 8 ->
  Znth (2 * k + t) (xt_net X0 X1 X2 X3 c) 0 = Znth (2 * c + t) (match k with 0 => X0 | 1 => X1 | 2 => X2 | _ => X3 end) 0.
Proof.
  intros X0 X1 X2 X3 c k t Hc Hk Ht L0 L1 L2 L3.
  assert (Hc' : c = 0 \/ c = 1 \/ c = 2 \/ c = 3) by lia.
  assert (Hk' : k = 0 \/ k = 1 \/ k = 2 \/ k = 3) by lia.
  assert (Ht' : t = 0 \/ t = 1) by lia.
  destruct Hc' as [-> | [-> | [-> | ->]]]; destruct Hk' as [-> | [-> | [-> | ->]]]; destruct Ht' as [-> | ->];
    unfold xt_net, x86_mm256_insertf128_pd, x86_mm256_castpd256_pd128, x86_mm256_unpacklo_pd, x86_mm256_unpackhi_pd, x86_mm256_permute2f128_pd;
    cbn;
    repeat rewrite Znth_agen by lia; cbn; try reflexivity.
Qed.

Lemma xb_split : forall X c t b, 0 <= t < 2 -> 0 <= b < 4 -> xb X (8 * c + 4 * t + b) = byte (Znth (2 * c + t) X 0) b.
Proof.
  intros X c t b Ht Hb. unfold xb.
  replace (8 * c + 4 * t + b) with (b + (2 * c + t) * 4) by ring.
  rewrite Z.div_add by lia. rewrite Z.mod_add by lia.
  rewrite (Z.div_small b 4) by lia. rewrite (Z.mod_small b 4) by lia. f_equal; try lia.
Qed.

Definition xt_mon (M : list Z) (c : Z) : bool := Z.testbit (Znth (2 * c + 1) M 0) 31.

Lemma div2_small : forall c t, 0 <= t < 2 -> (2 * c + t) / 2 = c /\ (2 * c + t) mod 2 = t.
Proof.
  intros c t Ht. replace (2 * c + t) with (t + c * 2) by ring.
  rewrite Z.div_add by lia. rewrite Z.mod_add by lia. rewrite (Z.div_small t 2) by lia. rewrite (Z.mod_small t 2) by lia. lia.
Qed.

Lemma maskload_word : forall M T i c t, 0 <= c < 4 -> 0 <= t < 2 ->
  Znth (2 * c + t) (x86_mm256_maskload_pd_b M T i) 0 = if xt_mon M c then x86_word_b T (i + 8 * c + 4 * t) else 0.
Proof.
  intros M T i c t Hc Ht. unfold x86_mm256_maskload_pd_b. rewrite Znth_agen by lia.
  destruct (div2_small c t Ht) as [E1 E2]. rewrite E1, E2.
  unfold xt_mon. destruct (Z.testbit (Znth (2 * c + 1) M 0) 31); f_equal; lia.
Qed.

Lemma Zlength_maskload : forall M T i, Zlength (x86_mm256_maskload_pd_b M T i) = 8.
Proof. intros. unfold x86_mm256_maskload_pd_b. apply Zlength_agen. lia. Qed.

Lemma split_r : forall r, 0 <= r < 8 -> exists t b, r = 4 * t + b /\ 0 <= t < 2 /\ 0 <= b < 4.
Proof.
  intros r Hr. assert (r < 4 \/ 4 <= r) as [H | H] by lia.
  - exists 0, r. lia.
  - exists 1, (r - 4). lia.
Qed.

Lemma maskload_xb : forall M T i c r, xt_bytes T = 1 -> xt_mon M c = true -> 0 <= c < 4 -> 0 <= r < 8 ->
  xb (x86_mm256_maskload_pd_b M T i) (8 * c + r) = Znth (i + 8 * c + r) T 0.
Proof.
  intros M T i c r Hb Hm Hc Hr.
  destruct (split_r r Hr) as (t & b & -> & Ht & Hb4).
  replace (8 * c + (4 * t + b)) with (8 * c + 4 * t + b) by ring.
  rewrite xb_split by assumption. rewrite maskload_word by assumption. rewrite Hm.
  unfold x86_word_b. rewrite byte_pk4 by lia.
  assert (b = 0 \/ b = 1 \/ b = 2 \/ b = 3) as [-> | [-> | [-> | ->]]] by lia; cbn;
    rewrite (Z.mod_small (Znth _ T 0) 256) by (apply (xt_bytes_Znth T _ Hb)); f_equal; ring.
Qed.

Lemma maskload_xb_off : forall M T i c r, xt_mon M c = false -> 0 <= c < 4 -> 0 <= r < 8 ->
  xb (x86_mm256_maskload_pd_b M T i) (8 * c + r) = 0.
Proof.
  intros M T i c r Hm Hc Hr.
  destruct (split_r r Hr) as (t & b & -> & Ht & Hb4).
  replace (8 * c + (4 * t + b)) with (8 * c + 4 * t + b) by ring.
  rewrite xb_split by assumption. rewrite maskload_word by assumption. rewrite Hm.
  unfold byte. rewrite Z.div_0_l by (apply Z.pow_nonzero; lia). reflexivity.
Qed.

Lemma split_m : forall m, 0 <= m < 32 -> exists k t b, m = 8 * k + 4 * t + b /\ 0 <= k < 4 /\ 0 <= t < 2 /\ 0 <= b < 4.
Proof.
  intros m Hm.
  exists (m / 8), ((m mod 8) / 4), (m mod 4).
  pose proof (Z.div_mod m 8 ltac:(lia)). pose proof (Z.mod_pos_bound m 8 ltac:(lia)).
  pose proof (Z.div_mod (m mod 8) 4 ltac:(lia)). pose proof (Z.mod_pos_bound (m mod 8) 4 ltac:(lia)).
  assert (E : m mod 4 = (m mod 8) mod 4) by (apply (Znumtheory.Zmod_div_mod 4 8 m); [lia | lia | exists 2; reflexivity]).
  pose proof (Z.div_lt_upper_bound (m mod 8) 4 2 ltac:(lia) ltac:(lia)). pose proof (Z.div_pos (m mod 8) 4 ltac:(lia) ltac:(lia)).
  pose proof (Z.div_lt_upper_bound m 8 4 ltac:(lia) ltac:(lia)). pose proof (Z.div_pos m 8 ltac:(lia) ltac:(lia)).
  repeat split; lia.
Qed.

(* byte m of v0_c = byte (8c + m mod 8) of the row register X_{m/8} *)
Lemma xt_net_xb : forall X0 X1 X2 X3 c m, 0 <= c < 4 -> 0 <= m < 32 ->
  Zlength X0 = 8 -> Zlength X1 = 8 -> Zlength X2 = 8 -> Zlength X3 = 8 ->
  xb (xt_net X0 X1 X2 X3 c) m = xb (match m / 8 with 0 => X0 | 1 => X1 | 2 => X2 | _ => X3 end) (8 * c + m mod 8).
Proof.
  intros X0 X1 X2 X3 c m Hc Hm L0 L1 L2 L3.
  destruct (split_m m Hm) as (k & t & b & -> & Hk & Ht & Hb).
  assert (E1 : (8 * k + 4 * t + b) / 8 = k) by (replace (8 * k + 4 * t + b) with ((4 * t + b) + k * 8) by ring; rewrite Z.div_add by lia; rewrite (Z.div_small (4 * t + b) 8) by lia; lia).
  assert (E2 : (8 * k + 4 * t + b) mod 8 = 4 * t + b) by (replace (8 * k + 4 * t + b) with ((4 * t + b) + k * 8) by ring; rewrite Z.mod_add by lia; apply Z.mod_small; lia).
  rewrite E1, E2.
  rewrite xb_split by assumption.
  replace (8 * c + (4 * t + b)) with (8 * c + 4 * t + b) by ring.
  rewrite xb_split by assumption.
  rewrite xt_net_word by (try assumption; lia).
  reflexivity.
Qed.
