(* ISA-independent kernel specification. Memory bytes in these lists are signed. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
Open Scope Z_scope.

Definition qs8_acc (azp bzp am bm a b : Z) : Z :=
  RvvModel.u32 ((a-azp)*am + (b-bzp)*bm).
Definition qs8_lane (azp bzp am bm sh ozp omin omax a b : Z) : Z :=
  let acc := RvvModel.s32 (qs8_acc azp bzp am bm a b) in
  let q := (acc + 2^(sh-1)) / 2^sh in
  let h := RvvModel.clampZ (-32768) 32767 q in
  let h := RvvModel.clampZ (-32768) 32767 (h+ozp) in
  Z.min omax (Z.max omin (RvvModel.clampZ (-128) 127 h)).
Definition qs8_list (azp bzp am bm sh ozp omin omax : Z) (A B : list Z) : list Z :=
  map (fun ab => qs8_lane azp bzp am bm sh ozp omin omax (fst ab) (snd ab)) (combine A B).

Lemma qs8_length : forall azp bzp am bm sh ozp omin omax A B,
  length (qs8_list azp bzp am bm sh ozp omin omax A B) = Nat.min (length A) (length B).
Proof. intros. unfold qs8_list. rewrite map_length, combine_length. reflexivity. Qed.

Lemma qs8_nth : forall azp bzp am bm sh ozp omin omax n A B,
  (n < length A)%nat -> (n < length B)%nat ->
  nth n (qs8_list azp bzp am bm sh ozp omin omax A B) 0 =
  qs8_lane azp bzp am bm sh ozp omin omax (nth n A 0) (nth n B 0).
Proof.
  intros azp bzp am bm sh ozp omin omax n.
  induction n; intros A B HA HB; destruct A; destruct B; simpl in *; try lia; try reflexivity.
  apply IHn; lia.
Qed.

Lemma qs8_Znth : forall azp bzp am bm sh ozp omin omax j A B,
  0 <= j < Zlength A -> j < Zlength B ->
  Znth j (qs8_list azp bzp am bm sh ozp omin omax A B) 0 =
  qs8_lane azp bzp am bm sh ozp omin omax (Znth j A 0) (Znth j B 0).
Proof.
  intros. unfold Znth. apply qs8_nth; rewrite Zlength_correct in *; lia.
Qed.

Lemma qs8_app : forall azp bzp am bm sh ozp omin omax A B C D,
  length A = length B ->
  qs8_list azp bzp am bm sh ozp omin omax (A++C) (B++D) =
  qs8_list azp bzp am bm sh ozp omin omax A B ++ qs8_list azp bzp am bm sh ozp omin omax C D.
Proof.
  intros azp bzp am bm sh ozp omin omax A.
  induction A; intros B C D H; destruct B; simpl in H; try lia; try reflexivity.
  cbn [app qs8_list combine map fst snd]. f_equal. apply IHA. lia.
Qed.
