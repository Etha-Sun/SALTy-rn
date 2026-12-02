(* NEON kernel model (main loop of 32, tail loop of 8, lane stores) and its equivalence to the per-lane list. *)
Require Import ZArith List Lia.
Require Import LaneBase LaneLemmas NeonLists ElemBridge NeonBlocks NeonTail.
Import ListNotations.
Open Scope Z_scope.

Definition nround8 (n : nat) : nat := ((n + 7) / 8 * 8)%nat.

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

Fixpoint neon_run (p : params) (fuel n : nat) (a b : list Z) : list Z :=
  match fuel with
  | O => []
  | S f =>
    if (32 <=? n)%nat then neon_st1_s8 (neon_block32 p a b) ++ neon_run p f (n - 32) (skipn 32 a) (skipn 32 b)
    else if (8 <=? n)%nat then neon_st1_s8 (neon_block8 p a b) ++ neon_run p f (n - 8) (skipn 8 a) (skipn 8 b)
    else if (n =? 0)%nat then []
    else neon_tail_bytes (neon_block8 p a b) (Z.of_nat n)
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

Lemma forall_split : forall (P : Z -> Prop) (l : list Z) m r, Forall P (firstn (m + r) l) ->
  Forall P (firstn m l) /\ Forall P (firstn r (skipn m l)).
Proof.
  intros P l m r F. rewrite firstn_split in F. apply Forall_app in F. exact F.
Qed.

Theorem neon_run_lanes : forall fuel n p a b, (n <= fuel)%nat ->
  (nround8 n <= length a)%nat -> (nround8 n <= length b)%nat ->
  Forall i8 (firstn (nround8 n) a) -> Forall i8 (firstn (nround8 n) b) ->
  neon_run p fuel n a b = firstn n (map2 (neon_lane p) a b).
Proof.
  induction fuel as [|f IH]; intros n p a b Hf Ha Hb Fa Fb.
  - assert (n = 0%nat) by lia. subst. reflexivity.
  - unfold nround8 in *. cbn [neon_run].
    destruct (32 <=? n)%nat eqn:E32.
    + apply Nat.leb_le in E32.
      rewrite (round_step 32 n) in Ha, Hb, Fa, Fb by (first [reflexivity | lia]).
      destruct (forall_split i8 a 32 _ Fa) as (Fa0 & Fa1). destruct (forall_split i8 b 32 _ Fb) as (Fb0 & Fb1).
      unfold neon_st1_s8. rewrite neon_block32_lanes by lia.
      rewrite IH by (first [assumption | rewrite length_skipn; lia | lia]).
      rewrite map2_skipn, map2_firstn.
      rewrite <- firstn_split. f_equal. lia.
    + destruct (8 <=? n)%nat eqn:E8.
      * apply Nat.leb_le in E8. apply Nat.leb_gt in E32.
        rewrite (round_step 8 n) in Ha, Hb, Fa, Fb by (first [reflexivity | lia]).
        destruct (forall_split i8 a 8 _ Fa) as (Fa0 & Fa1). destruct (forall_split i8 b 8 _ Fb) as (Fb0 & Fb1).
        unfold neon_st1_s8. rewrite neon_block8_lanes by lia.
        rewrite IH by (first [assumption | rewrite length_skipn; lia | lia]).
        rewrite map2_skipn, map2_firstn.
        rewrite <- firstn_split. f_equal. lia.
      * apply Nat.leb_gt in E8.
        destruct (n =? 0)%nat eqn:E0.
        -- apply Nat.eqb_eq in E0. subst. reflexivity.
        -- apply Nat.eqb_neq in E0.
           rewrite (round_small n) in Ha, Hb, Fa, Fb by lia.
           rewrite neon_block8_lanes by lia.
           assert (HL : length (map2 (neon_lane p) (firstn 8 a) (firstn 8 b)) = 8%nat).
           { clear - Ha Hb. revert a b Ha Hb. generalize (neon_lane p). intros g a b Ha Hb.
             do 8 (destruct a as [|? a]; [simpl in Ha; lia|]). do 8 (destruct b as [|? b]; [simpl in Hb; lia|]).
             reflexivity. }
           assert (HF : Forall i8 (map2 (neon_lane p) (firstn 8 a) (firstn 8 b))).
           { clear. generalize (firstn 8 a) (firstn 8 b). intros l m. revert m.
             induction l as [|x l IH']; intros m; simpl; [constructor|].
             destruct m as [|y m]; [constructor|]. constructor; [apply neon_lane_i8 | apply IH']. }
           rewrite neon_tail_bytes_ok by (first [assumption | lia]).
           rewrite map2_firstn, Nat2Z.id, firstn_firstn.
           replace (Nat.min n 8) with n by lia.
           reflexivity.
Qed.
