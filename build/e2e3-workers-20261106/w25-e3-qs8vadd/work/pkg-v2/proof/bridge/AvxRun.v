(* AVX2 kernel model (main loop of 16, tail loop of 8, partial stores) and its equivalence to the per-lane list. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas AvxLists ElemBridge AvxBlocks AvxBlocks16 AvxTail AvxKernel.
Import ListNotations.
Open Scope Z_scope.

Lemma avx_block16_shape : forall p a b, avx_params_ok p ->
  (16 <= length a)%nat -> (16 <= length b)%nat -> Forall i8 (firstn 16 a) -> Forall i8 (firstn 16 b) ->
  exists N, length N = 16%nat /\ inr 8 N /\ avx_block16 p a b = words_of_lanes 8 4 N.
Proof.
  intros p a b Hp Ha Hb Fa Fb.
  destruct Hp as (Hs & Hmin & Hmax & Hz).
  destruct (split16 a Ha Fa) as (Fa0 & Fa1). destruct (split16 b Hb Fb) as (Fb0 & Fb1).
  assert (Ha1 : (8 <= length (skipn 8 a))%nat) by (rewrite length_skipn; lia).
  assert (Hb1 : (8 <= length (skipn 8 b))%nat) by (rewrite length_skipn; lia).
  unfold avx_block16. cbv zeta.
  rewrite (vacc8_lanes p a b) by (first [assumption | lia]).
  rewrite (vacc8_lanes p (skipn 8 a) (skipn 8 b)) by (first [assumption | lia]).
  apply tail16_words; lens.
Qed.

Lemma bytes_firstn2 : forall w0 w1 w2 w3 : Z,
  bytes_of_words (firstn 2 [w0; w1; w2; w3]) = firstn 8 (bytes_of_words [w0; w1; w2; w3]).
Proof.
  intros w0 w1 w2 w3. unfold bytes_of_words, lanes_of_words.
  destruct (lanes4 w0) as (a0&a1&a2&a3&E0). destruct (lanes4 w1) as (b0&b1&b2&b3&E1).
  cbn [firstn flat_map app]. rewrite E0, E1. cbn [app map firstn]. reflexivity.
Qed.

Lemma avx_store8 : forall p a b, avx_params_ok p ->
  (8 <= length a)%nat -> (8 <= length b)%nat -> Forall i8 (firstn 8 a) -> Forall i8 (firstn 8 b) ->
  avx_storel_epi64 (avx_block8 p a b) = map2 (avx_lane p) (firstn 8 a) (firstn 8 b).
Proof.
  intros p a b Hp Ha Hb Fa Fb.
  destruct (avx_block8_shape p a b Hp Ha Hb Fa Fb) as (N & HN & IN & E).
  destruct (words16_shape N HN IN) as (w0&w1&w2&w3&EW&R0&R1&R2&R3).
  unfold avx_storel_epi64. rewrite E, EW, bytes_firstn2. rewrite <- EW, <- E.
  rewrite avx_block8_bytes by assumption.
  assert (HL : length (map2 (avx_lane p) (firstn 8 a) (firstn 8 b)) = 8%nat)
    by (rewrite length_map2, !length_firstn; lia).
  rewrite firstn_app, HL, Nat.sub_diag, firstn_O, app_nil_r. rewrite firstn_all2 by lia. reflexivity.
Qed.

Lemma avx_store16 : forall p a b, avx_params_ok p ->
  (16 <= length a)%nat -> (16 <= length b)%nat -> Forall i8 (firstn 16 a) -> Forall i8 (firstn 16 b) ->
  avx_storeu_si128 (avx_block16 p a b) = map2 (avx_lane p) (firstn 16 a) (firstn 16 b).
Proof.
  intros p a b Hp Ha Hb Fa Fb.
  destruct (avx_block16_shape p a b Hp Ha Hb Fa Fb) as (N & HN & IN & E).
  destruct (words16_shape N HN IN) as (w0&w1&w2&w3&EW&R0&R1&R2&R3).
  unfold avx_storeu_si128. rewrite E, EW. cbn [firstn].
  rewrite <- EW, <- E. apply avx_block16_bytes; assumption.
Qed.

Definition round8 (n : nat) : nat := ((n + 7) / 8 * 8)%nat.

Lemma round_step : forall m n, (m mod 8 = 0)%nat -> (m <= n)%nat -> ((n + 7) / 8 * 8)%nat = (m + (n - m + 7) / 8 * 8)%nat.
Proof.
  intros m n Hm H. destruct (Nat.Div0.div_exact m 8) as [_ Hk]. specialize (Hk Hm).
  set (k := (m / 8)%nat) in *.
  assert (E : (n + 7 = (n - m + 7) + k * 8)%nat) by lia.
  rewrite E, Nat.div_add by lia. lia.
Qed.

Lemma round_small : forall n, (1 <= n)%nat -> (n < 8)%nat -> ((n + 7) / 8 * 8)%nat = 8%nat.
Proof.
  intros n H1 H2. assert (E : ((n + 7) / 8)%nat = 1%nat) by (symmetry; apply Nat.div_unique with (r := (n - 1)%nat); lia).
  rewrite E. reflexivity.
Qed.

Fixpoint avx_run (p : params) (fuel n : nat) (a b : list Z) : list Z :=
  match fuel with
  | O => []
  | S f =>
    if (16 <=? n)%nat then avx_storeu_si128 (avx_block16 p a b) ++ avx_run p f (n - 16) (skipn 16 a) (skipn 16 b)
    else if (8 <=? n)%nat then avx_storel_epi64 (avx_block8 p a b) ++ avx_run p f (n - 8) (skipn 8 a) (skipn 8 b)
    else if (n =? 0)%nat then []
    else avx_tail_bytes (avx_block8 p a b) (Z.of_nat n)
  end.

Lemma map2_nil_r : forall (f : Z -> Z -> Z) l, map2 f l [] = [].
Proof. intros f l. destruct l; reflexivity. Qed.

Lemma map2_skipn : forall (f : Z -> Z -> Z) m a b, map2 f (skipn m a) (skipn m b) = skipn m (map2 f a b).
Proof.
  intros f m. induction m as [|m IH]; intros a b; [reflexivity|].
  destruct a as [|x a]; destruct b as [|y b]; try reflexivity.
  - simpl. rewrite map2_nil_r. destruct m; reflexivity.
  - simpl. apply IH.
Qed.

Lemma map2_firstn : forall (f : Z -> Z -> Z) m a b, map2 f (firstn m a) (firstn m b) = firstn m (map2 f a b).
Proof.
  intros f m. induction m as [|m IH]; intros a b; [reflexivity|].
  destruct a as [|x a]; destruct b as [|y b]; try reflexivity. simpl. rewrite IH. reflexivity.
Qed.

Lemma firstn_split : forall (l : list Z) n m, firstn (n + m) l = firstn n l ++ firstn m (skipn n l).
Proof.
  intros l n. revert l. induction n as [|n IH]; intros l m; destruct l as [|x l]; cbn [firstn skipn app Nat.add]; try reflexivity.
  - rewrite firstn_nil. reflexivity.
  - f_equal. apply IH.
Qed.

Lemma forall_split : forall (P : Z -> Prop) (l : list Z) m r, Forall P (firstn (m + r) l) ->
  Forall P (firstn m l) /\ Forall P (firstn r (skipn m l)).
Proof.
  intros P l m r F. rewrite firstn_split in F. apply Forall_app in F. exact F.
Qed.

Theorem avx_run_lanes : forall fuel n p a b, (n <= fuel)%nat -> avx_params_ok p ->
  (round8 n <= length a)%nat -> (round8 n <= length b)%nat ->
  Forall i8 (firstn (round8 n) a) -> Forall i8 (firstn (round8 n) b) ->
  avx_run p fuel n a b = firstn n (map2 (avx_lane p) a b).
Proof.
  induction fuel as [|f IH]; intros n p a b Hf Hp Ha Hb Fa Fb.
  - assert (n = 0%nat) by lia. subst. reflexivity.
  - unfold round8 in *. cbn [avx_run].
    destruct (16 <=? n)%nat eqn:E16.
    + apply Nat.leb_le in E16.
      rewrite (round_step 16 n) in Ha, Hb, Fa, Fb by (first [reflexivity | lia]).
      destruct (forall_split i8 a 16 _ Fa) as (Fa0 & Fa1). destruct (forall_split i8 b 16 _ Fb) as (Fb0 & Fb1).
      rewrite avx_store16 by (first [assumption | lia]).
      rewrite IH by (first [assumption | rewrite length_skipn; lia | lia]).
      rewrite map2_skipn, map2_firstn.
      rewrite <- firstn_split. f_equal. lia.
    + destruct (8 <=? n)%nat eqn:E8.
      * apply Nat.leb_le in E8. apply Nat.leb_gt in E16.
        rewrite (round_step 8 n) in Ha, Hb, Fa, Fb by (first [reflexivity | lia]).
        destruct (forall_split i8 a 8 _ Fa) as (Fa0 & Fa1). destruct (forall_split i8 b 8 _ Fb) as (Fb0 & Fb1).
        rewrite avx_store8 by (first [assumption | lia]).
        rewrite IH by (first [assumption | rewrite length_skipn; lia | lia]).
        rewrite map2_skipn, map2_firstn.
        rewrite <- firstn_split. f_equal. lia.
      * apply Nat.leb_gt in E8.
        destruct (n =? 0)%nat eqn:E0.
        -- apply Nat.eqb_eq in E0. subst. reflexivity.
        -- apply Nat.eqb_neq in E0.
           rewrite (round_small n) in Ha, Hb, Fa, Fb by lia.
           rewrite avx_tail_ok by (first [assumption | lia]).
           rewrite map2_firstn, Nat2Z.id, firstn_firstn.
           replace (Nat.min n 8) with n by lia.
           reflexivity.
Qed.
