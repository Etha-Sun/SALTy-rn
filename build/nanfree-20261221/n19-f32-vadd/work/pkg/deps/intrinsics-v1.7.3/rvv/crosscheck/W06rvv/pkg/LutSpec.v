From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Import ListNotations.
Open Scope Z_scope.
Definition lut_list (TB X : list Z) : list Z := map (fun x => Znth x TB 0) X.
Definition vsetvl_rel (N avl vl : Z) : Prop :=
  (avl <= N /\ vl = avl) \/
  (N < avl /\ avl < 2 * N /\ avl <= 2 * vl /\ vl <= N) \/
  (2 * N <= avl /\ vl = N).

Lemma lut_list_Zlength : forall TB X, Zlength (lut_list TB X) = Zlength X.
Proof. intros. unfold lut_list. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma lut_list_app : forall TB X Y, lut_list TB (X ++ Y) = lut_list TB X ++ lut_list TB Y.
Proof. intros. unfold lut_list. apply map_app. Qed.

Lemma lut_sublist_sublist : forall (l : list Z) a b c d,
  0 <= a -> a <= b -> 0 <= c -> c + b <= d ->
  sublist a b (sublist c d l) = sublist (a + c) (b + c) l.
Proof.
  intros. unfold sublist.
  rewrite firstn_skipn_comm, firstn_firstn.
  replace (Nat.min (Z.to_nat c + Z.to_nat b) (Z.to_nat d)) with (Z.to_nat c + Z.to_nat b)%nat by lia.
  rewrite skipn_skipn.
  replace (Z.to_nat (a + c)) with (Z.to_nat a + Z.to_nat c)%nat by lia.
  replace (Z.to_nat (b + c)) with (Z.to_nat c + Z.to_nat b)%nat by lia.
  reflexivity.
Qed.

Lemma lut_sublist0_app : forall (Y T : list Z) r,
  Zlength Y = r -> sublist 0 r (Y ++ T) = Y.
Proof.
  intros. subst. apply sublist_app_exact1.
Qed.

Lemma lut_chunk : forall (TB Y T3 T4 : list Z) r,
  Zlength Y = r ->
  sublist 0 r (lut_list TB (sublist 0 r (Y ++ T3)) ++ T4) = lut_list TB Y.
Proof.
  intros. rewrite (lut_sublist0_app Y T3 r) by assumption.
  apply lut_sublist0_app. rewrite lut_list_Zlength. assumption.
Qed.

Lemma lut_sublist_end : forall (l : list Z) a, Zlength l <= a -> sublist a a l = nil.
Proof.
  intros. unfold sublist. apply skipn_all2. rewrite length_firstn.
  pose proof (Zlength_correct l). lia.
Qed.
