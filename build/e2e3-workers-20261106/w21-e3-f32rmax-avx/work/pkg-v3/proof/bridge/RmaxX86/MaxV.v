(* Value-order maximum algebra for x86 MAXPS (side B of the f32-rmax NEON/AVX equivalence).
   vkey: order embedding of NON-NaN binary32 patterns up to the sign of zero (key, but -0 is identified with +0).
   vmax a b = (vkey a > vkey b) ? a : b  -- on non-NaN lanes this is exactly x86_maxps.
   MaxOfV init A S r: r is one of init / A[i] (i in S) with maximal vkey (ties are not resolved: -0 vs +0). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From RmaxF32 Require Import LaneBase Core.
From X86Lanes Require Import AvxLists.
Import ListNotations.
Local Open Scope Z_scope.

Definition vkey (z : Z) : Z := if key z =? -1 then 0 else key z.
Definition vmax (a b : Z) : Z := if vkey b <? vkey a then a else b.

Lemma iszero_key : forall z, inrange z -> (x86_iszero z = true <-> (key z = 0 \/ key z = -1)).
Proof.
  intros z Hz. unfold inrange, M32 in Hz. unfold x86_iszero, key.
  rewrite Z.eqb_eq. destruct (Z.ltb_spec z 2147483648).
  - rewrite Z.mod_small by lia. lia.
  - assert (z mod 2147483648 = z - 2147483648).
    { replace z with ((z - 2147483648) + 1 * 2147483648) at 1 by lia.
      rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    lia.
Qed.

Lemma iszero_key_false : forall z, inrange z -> x86_iszero z = false -> key z <> 0 /\ key z <> -1.
Proof.
  intros z Hz H. pose proof (iszero_key z Hz) as Z. split; intro E;
  assert (x86_iszero z = true) by (apply Z; lia); congruence.
Qed.

Lemma vkey_key_le : forall a b, key a <= key b -> vkey a <= vkey b.
Proof. intros. unfold vkey. destruct (key a =? -1) eqn:E1; destruct (key b =? -1) eqn:E2; Z.to_euclidean_division_equations; lia. Qed.

Lemma vkey_le_key : forall a b, vkey a <= vkey b -> key a = key b \/ key a < key b \/ (key a = -1 /\ key b >= 0) \/ (key b = -1 /\ key a <= 0).
Proof. intros. unfold vkey in H. destruct (key a =? -1) eqn:E1; destruct (key b =? -1) eqn:E2;
  rewrite ?Z.eqb_eq, ?Z.eqb_neq in *; lia. Qed.

Lemma vkey_facts : forall z, inrange z ->
  (x86_iszero z = true /\ vkey z = 0 /\ (key z = 0 \/ key z = -1)) \/
  (x86_iszero z = false /\ vkey z = key z /\ key z <> 0 /\ key z <> -1).
Proof.
  intros z Hz. pose proof (iszero_key z Hz) as Z. destruct (x86_iszero z) eqn:I.
  - left. pose proof (proj1 Z eq_refl) as K. split; [reflexivity|]. split; [|exact K].
    unfold vkey. destruct (key z =? -1) eqn:E; [reflexivity | rewrite Z.eqb_neq in E; lia].
  - right. pose proof (iszero_key_false z Hz I) as [K1 K2]. split; [reflexivity|].
    split; [|split; assumption]. unfold vkey. destruct (key z =? -1) eqn:E; [rewrite Z.eqb_eq in E; lia | reflexivity].
Qed.

Lemma x86_maxps_vmax : forall a b, inrange a -> inrange b -> isnanb a = false -> isnanb b = false ->
  x86_maxps a b = vmax a b.
Proof.
  intros a b Ha Hb Na Nb. unfold x86_maxps, x86_fgt, vmax. rewrite Na, Nb. simpl.
  destruct (vkey_facts a Ha) as [(Ia & Va & Ka) | (Ia & Va & Ka1 & Ka2)];
  destruct (vkey_facts b Hb) as [(Ib & Vb & Kb) | (Ib & Vb & Kb1 & Kb2)];
  rewrite Ia, Ib; simpl;
  destruct (Z.ltb_spec (vkey b) (vkey a)); destruct (Z.ltb_spec (key b) (key a)); try reflexivity; exfalso; lia.
Qed.

Lemma vmax_cases : forall a b, vmax a b = a \/ vmax a b = b.
Proof. intros a b. unfold vmax. destruct (vkey b <? vkey a); [left|right]; reflexivity. Qed.

Lemma vkey_vmax : forall a b, vkey (vmax a b) = Z.max (vkey a) (vkey b).
Proof. intros a b. unfold vmax. destruct (Z.ltb_spec (vkey b) (vkey a)); lia. Qed.

(* ------------------------------------------------------------------ MaxOfV *)
Definition MaxOfV (init : Z) (A : list Z) (S : Z -> Prop) (r : Z) : Prop :=
  vkey init <= vkey r /\
  (forall i, S i -> vkey (Znth i A 0) <= vkey r) /\
  (r = init \/ exists i, S i /\ r = Znth i A 0).

Definition Good (init : Z) (A : list Z) (S : Z -> Prop) : Prop :=
  inrange init /\ isnanb init = false /\
  forall i, S i -> inrange (Znth i A 0) /\ isnanb (Znth i A 0) = false.

Lemma Good_sub : forall init A (S S' : Z -> Prop), Good init A S -> (forall i, S' i -> S i) -> Good init A S'.
Proof. intros init A S S' [H1 [H2 H3]] H. split; [exact H1|]. split; [exact H2|]. intros i Hi. apply H3, H. exact Hi. Qed.

Lemma MaxOfV_ext : forall init A (S S' : Z -> Prop) r,
  (forall i, S i <-> S' i) -> MaxOfV init A S r -> MaxOfV init A S' r.
Proof.
  intros init A S S' r H [H1 [H2 H3]]. unfold MaxOfV. split; [exact H1|]. split.
  - intros i Hi. apply H2. apply H. exact Hi.
  - destruct H3 as [E | [i [Hi E]]]; [left; exact E|]. right. exists i. split; [apply H; exact Hi | exact E].
Qed.

Lemma MaxOfV_good : forall init A S r, Good init A S -> MaxOfV init A S r -> inrange r /\ isnanb r = false.
Proof.
  intros init A S r [Hi [Ni HA]] [_ [_ H3]].
  destruct H3 as [E | [i [Hs E]]]; rewrite E; [split; assumption | apply HA; exact Hs].
Qed.

Lemma MaxOfV_comb : forall init A (S1 S2 : Z -> Prop) r1 r2,
  Good init A (fun i => S1 i \/ S2 i) ->
  MaxOfV init A S1 r1 -> MaxOfV init A S2 r2 -> MaxOfV init A (fun i => S1 i \/ S2 i) (x86_maxps r1 r2).
Proof.
  intros init A S1 S2 r1 r2 G M1 M2.
  assert (G1 : Good init A S1) by (eapply Good_sub; [exact G | intros; left; assumption]).
  assert (G2 : Good init A S2) by (eapply Good_sub; [exact G | intros; right; assumption]).
  destruct (MaxOfV_good _ _ _ _ G1 M1) as [R1 N1]. destruct (MaxOfV_good _ _ _ _ G2 M2) as [R2 N2].
  rewrite (x86_maxps_vmax r1 r2 R1 R2 N1 N2).
  destruct M1 as [H1 [H2 H3]]. destruct M2 as [G1' [G2' G3]].
  pose proof (vkey_vmax r1 r2) as K. pose proof (vmax_cases r1 r2) as C.
  split; [lia|]. split.
  - intros i [Hi|Hi]; [pose proof (H2 i Hi) | pose proof (G2' i Hi)]; lia.
  - destruct C as [E|E]; rewrite E.
    + destruct H3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [left; exact Hi | exact E3]].
    + destruct G3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [right; exact Hi | exact E3]].
Qed.

Lemma MaxOfV_step : forall init A (S : Z -> Prop) r p,
  Good init A (fun i => S i \/ i = p) ->
  MaxOfV init A S r -> MaxOfV init A (fun i => S i \/ i = p) (x86_maxps r (Znth p A 0)).
Proof.
  intros init A S r p G [H1 [H2 H3]].
  assert (G0 : Good init A S) by (eapply Good_sub; [exact G | intros; left; assumption]).
  assert (Hp : inrange (Znth p A 0) /\ isnanb (Znth p A 0) = false) by (destruct G as [_ [_ G]]; apply G; right; reflexivity).
  destruct (MaxOfV_good init A S r G0 (conj H1 (conj H2 H3))) as [R N].
  rewrite (x86_maxps_vmax r _ R (proj1 Hp) N (proj2 Hp)).
  pose proof (vkey_vmax r (Znth p A 0)) as K. pose proof (vmax_cases r (Znth p A 0)) as C.
  split; [lia|]. split.
  - intros i [Hi|Hi]; [pose proof (H2 i Hi) | subst i]; lia.
  - destruct C as [E|E]; rewrite E.
    + destruct H3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [left; exact Hi | exact E3]].
    + right. exists p. split; [right; reflexivity | reflexivity].
Qed.

Lemma MaxOfV_empty : forall init A (S : Z -> Prop), (forall i, ~ S i) -> MaxOfV init A S init.
Proof.
  intros init A S H. split; [lia|]. split; [intros i Hi; exfalso; apply (H i); exact Hi | left; reflexivity].
Qed.

(* ------------------------------------------------------------------ link to the key-order (exact) maximum of side A *)
Lemma MaxOf_MaxOfV_vkey : forall init A S rk rv,
  MaxOf init A S rk -> MaxOfV init A S rv -> vkey rk = vkey rv.
Proof.
  intros init A S rk rv [K1 [K2 K3]] [V1 [V2 V3]].
  assert (Hle : vkey rk <= vkey rv).
  { destruct K3 as [E | [i [Hs E]]]; [rewrite E; exact V1 | rewrite E; apply V2; exact Hs]. }
  assert (Hge : vkey rv <= vkey rk).
  { destruct V3 as [E | [i [Hs E]]].
    - rewrite E. apply vkey_key_le. exact K1.
    - rewrite E. apply vkey_key_le. apply K2. exact Hs. }
  lia.
Qed.

(* vkey-equal non-NaN patterns are numerically equal: same bits, or both zeros *)
Lemma vkey_eq_num : forall a b, inrange a -> inrange b -> vkey a = vkey b ->
  a = b \/ (x86_iszero a = true /\ x86_iszero b = true).
Proof.
  intros a b Ha Hb H. pose proof (iszero_key a Ha) as Za. pose proof (iszero_key b Hb) as Zb.
  unfold vkey in H.
  destruct (key a =? -1) eqn:E1; destruct (key b =? -1) eqn:E2; rewrite ?Z.eqb_eq, ?Z.eqb_neq in *.
  - right. split; [apply Za; lia | apply Zb; lia].
  - right. split; [apply Za; lia | apply Zb; lia].
  - right. split; [apply Za; lia | apply Zb; lia].
  - left. apply key_inj; [exact Ha | exact Hb | exact H].
Qed.
