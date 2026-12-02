(* Core vocabulary of the f32 reduce-max equivalence (A = NEON u16-acc4, B = RVV u8v).
   Everything is on bit patterns (Z in [0,2^32)).
   key      : order embedding of non-NaN binary32 patterns (-0 < +0, magnitudes ordered, sign flips order)
   kmax     : maximum in key order (the fmax of two non-NaN values)
   rmax_fold/rmax_bits/rmax_values: the exact-maximum fold over the first n elements, starting at init. *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From RmaxF32 Require Import LaneBase.
From SimpleC.SL Require Import FloatLib.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.

(* ------------------------------------------------------------------ bit-level floats *)
Definition inrange (z : Z) : Prop := 0 <= z < M32.

Definition isnanb (z : Z) : bool := 2139095040 <? z mod 2147483648.
Definition key (z : Z) : Z := if z <? 2147483648 then z else 2147483647 - z.
Definition kmax (a b : Z) : Z := if key a <=? key b then b else a.

(* ------------------------------------------------------------------ key / kmax *)
Lemma key_inj : forall a b, inrange a -> inrange b -> key a = key b -> a = b.
Proof.
  intros a b Ha Hb H. unfold inrange, M32 in *. unfold key in H.
  destruct (Z.ltb_spec a 2147483648), (Z.ltb_spec b 2147483648); lia.
Qed.

Lemma key_kmax : forall a b, key (kmax a b) = Z.max (key a) (key b).
Proof.
  intros a b. unfold kmax. destruct (Z.leb_spec (key a) (key b)); lia.
Qed.

Lemma kmax_cases : forall a b, kmax a b = a \/ kmax a b = b.
Proof. intros a b. unfold kmax. destruct (key a <=? key b); [right|left]; reflexivity. Qed.

Lemma kmax_comm_in : forall a b, inrange a -> inrange b -> kmax a b = kmax b a.
Proof.
  intros a b Ha Hb. unfold kmax. destruct (Z.leb_spec (key a) (key b)), (Z.leb_spec (key b) (key a)); try reflexivity.
  - assert (key a = key b) by lia. apply key_inj in H1; auto.
  - lia.
Qed.

Lemma isnanb_kmax : forall a b, isnanb a = false -> isnanb b = false -> isnanb (kmax a b) = false.
Proof. intros a b Ha Hb. destruct (kmax_cases a b) as [E|E]; rewrite E; assumption. Qed.

(* ------------------------------------------------------------------ generated lane lists *)
Definition vgen {A : Type} (n : Z) (f : Z -> A) : list A := map f (map Z.of_nat (seq 0 (Z.to_nat n))).

Lemma Zlength_vgen : forall {A : Type} (f : Z -> A) n, 0 <= n -> Zlength (vgen n f) = n.
Proof.
  intros. unfold vgen. rewrite Zlength_correct, length_map, length_map, length_seq. lia.
Qed.

Lemma Znth_map_poly : forall {A B : Type} (f : A -> B) (L : list A) j (d : B) (d' : A),
  0 <= j < Zlength L -> Znth j (map f L) d = f (Znth j L d').
Proof.
  intros A B f L j d d' H. unfold Znth.
  assert (Hn : (Z.to_nat j < length L)%nat) by (rewrite Zlength_correct in H; lia).
  rewrite (nth_indep (map f L) d (f d')) by (rewrite length_map; assumption).
  rewrite map_nth. reflexivity.
Qed.

Lemma Znth_vgen : forall {A : Type} (f : Z -> A) n j d, 0 <= j < n -> Znth j (vgen n f) d = f j.
Proof.
  intros A f n j d H. unfold vgen, Znth.
  assert (Hlt : (Z.to_nat j < Z.to_nat n)%nat) by lia.
  rewrite (nth_indep _ d (f 0)) by (rewrite length_map, length_map, length_seq; lia).
  rewrite map_nth. rewrite (nth_indep _ 0 (Z.of_nat 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth. rewrite seq_nth by lia. simpl. f_equal. lia.
Qed.

(* ------------------------------------------------------------------ MaxOf algebra (key order) *)
(* r is the maximum (in key order) of init and the elements A[i], i in S. *)
Definition MaxOf (init : Z) (A : list Z) (S : Z -> Prop) (r : Z) : Prop :=
  key init <= key r /\
  (forall i, S i -> key (Znth i A 0) <= key r) /\
  (r = init \/ exists i, S i /\ r = Znth i A 0).

Lemma MaxOf_ext : forall init A (S S' : Z -> Prop) r,
  (forall i, S i <-> S' i) -> MaxOf init A S r -> MaxOf init A S' r.
Proof.
  intros init A S S' r H [H1 [H2 H3]]. unfold MaxOf. split; [exact H1|]. split.
  - intros i Hi. apply H2. apply H. exact Hi.
  - destruct H3 as [E | [i [Hi E]]]; [left; exact E|]. right. exists i. split; [apply H; exact Hi | exact E].
Qed.

Lemma MaxOf_comb : forall init A (S1 S2 : Z -> Prop) r1 r2,
  MaxOf init A S1 r1 -> MaxOf init A S2 r2 -> MaxOf init A (fun i => S1 i \/ S2 i) (kmax r1 r2).
Proof.
  intros init A S1 S2 r1 r2 [H1 [H2 H3]] [G1 [G2 G3]].
  pose proof (key_kmax r1 r2) as K. pose proof (kmax_cases r1 r2) as C.
  split; [lia|]. split.
  - intros i [Hi|Hi]; [pose proof (H2 i Hi) | pose proof (G2 i Hi)]; lia.
  - destruct C as [E|E]; rewrite E.
    + destruct H3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [left; exact Hi | exact E3]].
    + destruct G3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [right; exact Hi | exact E3]].
Qed.

Lemma MaxOf_step : forall init A (S : Z -> Prop) r p,
  MaxOf init A S r -> MaxOf init A (fun i => S i \/ i = p) (kmax r (Znth p A 0)).
Proof.
  intros init A S r p [H1 [H2 H3]].
  pose proof (key_kmax r (Znth p A 0)) as K. pose proof (kmax_cases r (Znth p A 0)) as C.
  split; [lia|]. split.
  - intros i [Hi|Hi]; [pose proof (H2 i Hi) | subst i]; lia.
  - destruct C as [E|E]; rewrite E.
    + destruct H3 as [E3 | [i [Hi E3]]]; [left; exact E3 | right; exists i; split; [left; exact Hi | exact E3]].
    + right. exists p. split; [right; reflexivity | reflexivity].
Qed.

Lemma MaxOf_empty : forall init A (S : Z -> Prop), (forall i, ~ S i) -> MaxOf init A S init.
Proof.
  intros init A S H. split; [lia|]. split; [intros i Hi; exfalso; apply (H i); exact Hi | left; reflexivity].
Qed.

Lemma MaxOf_uniq : forall init A (S : Z -> Prop) r r',
  inrange init -> (forall i, S i -> inrange (Znth i A 0)) ->
  MaxOf init A S r -> MaxOf init A S r' -> r = r'.
Proof.
  intros init A S r r' Hi HA [H1 [H2 H3]] [G1 [G2 G3]].
  assert (Hr : inrange r) by (destruct H3 as [E | [i [Hs E]]]; [rewrite E; exact Hi | rewrite E; apply HA; exact Hs]).
  assert (Hr' : inrange r') by (destruct G3 as [E | [i [Hs E]]]; [rewrite E; exact Hi | rewrite E; apply HA; exact Hs]).
  apply key_inj; [exact Hr | exact Hr' |].
  destruct H3 as [E | [i [Hs E]]]; destruct G3 as [E' | [i' [Hs' E']]].
  - subst r r'. lia.
  - pose proof (H2 i' Hs') as P. rewrite <- E' in P. subst r. lia.
  - pose proof (G2 i Hs) as P. rewrite <- E in P. subst r'. lia.
  - pose proof (G2 i Hs) as P. rewrite <- E in P. pose proof (H2 i' Hs') as P'. rewrite <- E' in P'. lia.
Qed.

(* ------------------------------------------------------------------ the exact maximum *)
Definition rmax_fold (init : Z) (l : list Z) : Z := fold_left kmax l init.
Definition rmax_bits (init : Z) (n : Z) (A : list Z) : Z := rmax_fold init (sublist 0 n A).

Lemma rmax_fold_nil : forall init, rmax_fold init [] = init.
Proof. reflexivity. Qed.

Lemma rmax_fold_cons : forall x t init, rmax_fold init (x :: t) = rmax_fold (kmax init x) t.
Proof. reflexivity. Qed.

Lemma rmax_fold_app : forall l1 l2 init, rmax_fold init (l1 ++ l2) = rmax_fold (rmax_fold init l1) l2.
Proof. intros. unfold rmax_fold. apply fold_left_app. Qed.

Lemma fold_ge_init : forall (l : list Z) init, key init <= key (rmax_fold init l).
Proof.
  induction l as [|x t IH]; intros init.
  - unfold rmax_fold; simpl. lia.
  - rewrite rmax_fold_cons. specialize (IH (kmax init x)). rewrite key_kmax in IH. lia.
Qed.

Lemma fold_ge_elem : forall (l : list Z) init i, 0 <= i < Zlength l -> key (Znth i l 0) <= key (rmax_fold init l).
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. rewrite rmax_fold_cons.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (fold_ge_init t (kmax init x)). rewrite key_kmax in H. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma fold_cases : forall (l : list Z) init,
  rmax_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmax_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init.
  - left. reflexivity.
  - rewrite rmax_fold_cons. destruct (IH (kmax init x)) as [E | [i [Hi E]]].
    + destruct (kmax_cases init x) as [K|K].
      * left. rewrite K in E |- *. exact E.
      * right. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|].
        rewrite Znth0_cons. rewrite K in E |- *. exact E.
    + right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rmax_bits_MaxOf : forall init n A, 0 <= n <= Zlength A ->
  MaxOf init A (fun i => 0 <= i < n) (rmax_bits init n A).
Proof.
  intros init n A Hn.
  assert (Hl : Zlength (sublist 0 n A) = n) by (rewrite Zlength_sublist by lia; lia).
  unfold rmax_bits. split; [apply fold_ge_init|]. split.
  - intros i Hi. rewrite <- (Znth_sublist0 0 i n A) by lia. apply fold_ge_elem. lia.
  - destruct (fold_cases (sublist 0 n A) init) as [E | [i [Hi E]]]; [left; exact E|].
    right. exists i. rewrite Hl in Hi. split; [lia|]. rewrite E. apply Znth_sublist0. lia.
Qed.

Lemma rmax_bits_step : forall init n A, inrange init -> (forall i, 0 <= i < Zlength A -> inrange (Znth i A 0)) ->
  0 <= n -> n + 1 <= Zlength A ->
  rmax_bits init (n + 1) A = kmax (rmax_bits init n A) (Znth n A 0).
Proof.
  intros init n A Hi HA H1 H2.
  apply (MaxOf_uniq init A (fun i => 0 <= i < n + 1)); [exact Hi | intros i Hs; apply HA; lia | apply rmax_bits_MaxOf; lia|].
  eapply MaxOf_ext; [|apply MaxOf_step with (S := fun i => 0 <= i < n) (p := n); apply rmax_bits_MaxOf; lia].
  intros i. simpl. lia.
Qed.

Lemma rmax_bits_0 : forall init A, rmax_bits init 0 A = init.
Proof. intros. reflexivity. Qed.

(* ------------------------------------------------------------------ fp32-level definitions used by spec.c *)
Definition bitsl (X : list fp32) : list Z := map bits32 X.
Definition fz : fp32 := of32 0.

Lemma Zlength_bitsl : forall X, Zlength (bitsl X) = Zlength X.
Proof. intros. unfold bitsl. rewrite !Zlength_correct, length_map. reflexivity. Qed.

Lemma Znth_bitsl : forall X i, 0 <= i < Zlength X -> Znth i (bitsl X) 0 = bits32 (Znth i X fz).
Proof. intros. unfold bitsl. apply Znth_map_poly. exact H. Qed.

Lemma bitsl_range : forall X i, 0 <= i < Zlength X -> inrange (Znth i (bitsl X) 0).
Proof. intros. rewrite Znth_bitsl by exact H. apply bits32_range. Qed.

Definition rmax_values (init : fp32) (n : Z) (X : list fp32) : fp32 :=
  of32 (rmax_bits (bits32 init) n (bitsl X)).

(* no-NaN condition of spec.c (bit-level: exponent field all ones and non-zero mantissa is a NaN) *)
Definition no_nan (x : fp32) : Prop := isnanb (bits32 x) = false.
Definition no_nan_list (X : list fp32) (n : Z) : Prop :=
  forall i, 0 <= i < n -> isnanb (bits32 (Znth i X fz)) = false.

Definition nnl (A : list Z) (n : Z) : Prop := forall i, 0 <= i < n -> isnanb (Znth i A 0) = false.

Lemma no_nan_list_nnl : forall X n, n <= Zlength X -> no_nan_list X n -> nnl (bitsl X) n.
Proof.
  intros X n Hn H i Hi. rewrite Znth_bitsl by lia. apply H. exact Hi.
Qed.

Lemma nnl_mono : forall A n m, m <= n -> nnl A n -> nnl A m.
Proof. intros A n m H H1 i Hi. apply H1. lia. Qed.

(* the maximum of NaN-free values is NaN-free *)
Lemma fold_nn : forall (l : list Z) init,
  isnanb init = false -> (forall i, 0 <= i < Zlength l -> isnanb (Znth i l 0) = false) ->
  isnanb (rmax_fold init l) = false.
Proof.
  intros l init Hi HA. destruct (fold_cases l init) as [E | [i [Hs E]]].
  - rewrite E. exact Hi.
  - rewrite E. apply HA. exact Hs.
Qed.

Lemma rmax_bits_nn : forall init n A, 0 <= n <= Zlength A -> isnanb init = false -> nnl A n ->
  isnanb (rmax_bits init n A) = false.
Proof.
  intros init n A Hn Hi HA. destruct (rmax_bits_MaxOf init n A Hn) as [_ [_ [E | [i [Hs E]]]]].
  - rewrite E. exact Hi.
  - rewrite E. apply HA. exact Hs.
Qed.
