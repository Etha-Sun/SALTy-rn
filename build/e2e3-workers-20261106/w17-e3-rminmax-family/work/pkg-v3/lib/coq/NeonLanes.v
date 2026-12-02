(* Lane algebra of the NEON s8/u8 rmin/rmax/rminmax proofs (shared library, Coq side): strided-class extrema,
   loop steps, merge and reduction tree, for both ops (max, min) and both element types (s8, u8). *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SetsClass.SetsClass. Import SetsNotation.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope sets.
Local Open Scope string_scope.
From VekLib Require Import Vspec NeonModel.
Import Snaive_C_Rules64.
Local Open Scope sac.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

(* ---- generated lane vectors ---- *)
Definition vgen (f : Z -> Z) (n : Z) : list Z := map f (map Z.of_nat (seq 0 (Z.to_nat n))).

Lemma Zlength_vgen : forall f n, 0 <= n -> Zlength (vgen f n) = n.
Proof.
  intros. unfold vgen. rewrite Zlength_correct, length_map, length_map, length_seq. lia.
Qed.

Lemma Znth_vgen : forall f n j, 0 <= j < n -> Znth j (vgen f n) 0 = f j.
Proof.
  intros. unfold vgen, Znth.
  assert (Hlt : (Z.to_nat j < Z.to_nat n)%nat) by lia.
  rewrite (nth_indep _ 0 (f 0)) by (rewrite length_map, length_map, length_seq; lia).
  rewrite map_nth. rewrite (nth_indep _ 0 (Z.of_nat 0)) by (rewrite length_map, length_seq; lia).
  rewrite map_nth. rewrite seq_nth by lia. simpl. f_equal. lia.
Qed.

(* ---- modular-arithmetic helpers (lia does not prove divisibility facts about mod) ---- *)
Lemma mod_shift : forall m pos, 0 < m -> (pos + m) mod m = pos mod m.
Proof. intros. replace (pos + m) with (pos + 1 * m) by lia. apply Z.mod_add. lia. Qed.

Lemma set_step : forall m pos c i, 0 < m -> 0 <= pos -> pos mod m = 0 -> 0 <= c < m ->
  ((0 <= i < pos + m /\ i mod m = c) <-> ((0 <= i < pos /\ i mod m = c) \/ i = pos + c)).
Proof.
  intros m pos c i Hm Hpos Hp Hc.
  pose proof (Z.div_mod pos m ltac:(lia)) as Hd. rewrite Hp in Hd.
  remember (pos / m) as k.
  assert (Hpk : pos = m * k) by lia.
  split.
  - intros [[H0 H1] H2]. destruct (Z_lt_ge_dec i pos) as [H|H]; [left; lia|right].
    assert (E : (i + (- k) * m) mod m = i mod m) by (apply Z.mod_add; lia).
    assert (E2 : (i - pos) mod m = i - pos) by (apply Z.mod_small; lia).
    replace (i + (- k) * m) with (i - pos) in E by (rewrite Hpk; ring).
    lia.
  - intros [[[H0 H1] H2] | H].
    + split; [lia | exact H2].
    + subst i. split; [lia|].
      replace (pos + c) with (c + k * m) by (rewrite Hpk; ring).
      rewrite Z.mod_add by lia. apply Z.mod_small. lia.
Qed.

Lemma mod_16_32 : forall i j, 0 <= j < 16 -> (i mod 16 = j <-> (i mod 32 = j \/ i mod 32 = 16 + j)).
Proof.
  intros i j Hj.
  pose proof (Z.div_mod i 32 ltac:(lia)) as Hd.
  pose proof (Z.mod_pos_bound i 32 ltac:(lia)) as Hb.
  remember (i mod 32) as r. remember (i / 32) as q.
  assert (E : i mod 16 = r mod 16).
  { replace i with (r + (2 * q) * 16) by lia. rewrite Z.mod_add by lia. reflexivity. }
  rewrite E.
  destruct (Z_lt_ge_dec r 16) as [H|H].
  - rewrite (Z.mod_small r 16) by lia. lia.
  - assert (E2 : r mod 16 = r - 16).
    { replace r with ((r - 16) + 1 * 16) at 1 by lia. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    rewrite E2. lia.
Qed.

Lemma c16 : forall r, 0 <= r < 16 -> r=0\/r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7\/r=8\/r=9\/r=10\/r=11\/r=12\/r=13\/r=14\/r=15.
Proof. intros r H. lia. Qed.

Ltac pick := first [ solve [split; lia] | (left; pick) | (right; pick) ].

(* ======== max ======== *)
(* r is the max of init and of A[i] over the index set S. *)
Definition MaxOf (init : Z) (A : list Z) (S : Z -> Prop) (r : Z) : Prop :=
  init <= r /\ (forall i, S i -> Znth i A 0 <= r) /\ (r = init \/ exists i, S i /\ Znth i A 0 = r).

(* Lane value r of a vector accumulating the strided class {i < pos | i mod m = c} (together with init). *)
Definition LaneMax (init : Z) (A : list Z) (pos m c : Z) (r : Z) : Prop :=
  MaxOf init A (fun i => 0 <= i < pos /\ i mod m = c) r.

(* 16 lanes: lane j holds the class (off + j) modulo m; pos is a multiple of m. *)
Definition lane_inv_max (init : Z) (A : list Z) (pos m off : Z) (V : list Z) : Prop :=
  Zlength V = 16 /\ 0 <= pos /\ pos mod m = 0 /\
  forall j, 0 <= j < 16 -> LaneMax init A pos m (off + j) (Znth j V 0).

Lemma MaxOf_ext : forall init A (S S' : Z -> Prop) r,
  (forall i, S i <-> S' i) -> MaxOf init A S r -> MaxOf init A S' r.
Proof.
  intros init A S S' r H [H1 [H2 H3]]. unfold MaxOf. split; [exact H1|]. split.
  - intros i Hi. apply H2. apply H. exact Hi.
  - destruct H3 as [E | [i [Hi E]]]; [left; exact E|]. right. exists i. split; [apply H; exact Hi | exact E].
Qed.

Lemma MaxOf_comb : forall init A (S1 S2 : Z -> Prop) r1 r2,
  MaxOf init A S1 r1 -> MaxOf init A S2 r2 -> MaxOf init A (fun i => S1 i \/ S2 i) (zmax r1 r2).
Proof.
  intros init A S1 S2 r1 r2 [H1 [H2 H3]] [G1 [G2 G3]]. unfold zmax. split.
  - lia.
  - split.
    + intros i [Hi|Hi]; [pose proof (H2 i Hi) | pose proof (G2 i Hi)]; lia.
    + destruct (Z.max_spec r1 r2) as [[Hl Hm]|[Hl Hm]]; rewrite Hm;
      first [ (destruct G3 as [E | [i [Hi E]]]; [left; lia | right; exists i; split; [right; exact Hi | exact E]])
            | (destruct H3 as [E | [i [Hi E]]]; [left; lia | right; exists i; split; [left; exact Hi | exact E]]) ].
Qed.

Lemma MaxOf_step : forall init A (S : Z -> Prop) r p,
  MaxOf init A S r -> MaxOf init A (fun i => S i \/ i = p) (zmax r (Znth p A 0)).
Proof.
  intros init A S r p [H1 [H2 H3]]. unfold zmax. split.
  - lia.
  - split.
    + intros i [Hi|Hi]; [pose proof (H2 i Hi) | subst i]; lia.
    + destruct (Z.max_spec r (Znth p A 0)) as [[Hl Hm]|[Hl Hm]]; rewrite Hm;
      first [ (right; exists p; split; [right; reflexivity | reflexivity])
            | (destruct H3 as [E | [i [Hi E]]]; [left; exact E | right; exists i; split; [left; exact Hi | exact E]]) ].
Qed.

Lemma MaxOf_empty : forall init A (S : Z -> Prop), (forall i, ~ S i) -> MaxOf init A S init.
Proof.
  intros init A S H. split; [lia|]. split; [intros i Hi; exfalso; apply (H i); exact Hi | left; reflexivity].
Qed.

Lemma MaxOf_uniq : forall init A (S : Z -> Prop) r r', MaxOf init A S r -> MaxOf init A S r' -> r = r'.
Proof.
  intros init A S r r' [H1 [H2 H3]] [G1 [G2 G3]].
  destruct H3 as [E | [i [Hi E]]]; destruct G3 as [E' | [i' [Hi' E']]].
  - lia.
  - pose proof (H2 i' Hi'). lia.
  - pose proof (G2 i Hi). lia.
  - pose proof (G2 i Hi). pose proof (H2 i' Hi'). lia.
Qed.

(* ---- rmax_values as a MaxOf over the prefix ---- *)
Lemma nr_fold_max_init : forall (l : list Z) init, init <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - lia.
  - specialize (IH (zmax init x)). unfold zmax in *. lia.
Qed.

Lemma nr_fold_max_elem : forall (l : list Z) init i, 0 <= i < Zlength l -> Znth i l 0 <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (nr_fold_max_init t (zmax init x)). unfold zmax in *. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma nr_fold_max_cases : forall (l : list Z) init,
  rmax_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmax_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - left. reflexivity.
  - destruct (IH (zmax init x)) as [E | [i [Hi E]]].
    + unfold zmax in *. destruct (Z.le_ge_cases init x) as [H|H];
      first [ (right; exists 0; split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|];
               rewrite Znth0_cons, E; lia)
            | (left; rewrite E; lia) ].
    + unfold zmax in *. right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rmax_values_MaxOf : forall init n A, 0 <= n <= Zlength A ->
  MaxOf init A (fun i => 0 <= i < n) (rmax_values init n A).
Proof.
  intros init n A Hn.
  assert (Hl : Zlength (sublist 0 n A) = n) by (rewrite Zlength_sublist by lia; lia).
  assert (Hv : rmax_values init n A = rmax_fold init (sublist 0 n A)) by reflexivity.
  rewrite Hv. split; [apply nr_fold_max_init|]. split.
  - intros i Hi. rewrite <- (Znth_sublist0 0 i n A) by lia. apply nr_fold_max_elem. lia.
  - destruct (nr_fold_max_cases (sublist 0 n A) init) as [E | [i [Hi E]]]; [left; exact E|].
    right. exists i. rewrite Hl in Hi. split; [lia|]. rewrite E. symmetry. apply Znth_sublist0. lia.
Qed.

Lemma rmax_values_step : forall init n A, 0 <= n -> n + 1 <= Zlength A ->
  rmax_values init (n + 1) A = zmax (rmax_values init n A) (Znth n A 0).
Proof.
  intros init n A H1 H2.
  apply (MaxOf_uniq init A (fun i => 0 <= i < n + 1)); [apply rmax_values_MaxOf; lia|].
  eapply MaxOf_ext; [|apply MaxOf_step with (S := fun i => 0 <= i < n) (p := n); apply rmax_values_MaxOf; lia].
  intros i. simpl. lia.
Qed.

Lemma rmax_values_0 : forall init A, rmax_values init 0 A = init.
Proof. intros. reflexivity. Qed.

(* ---- lane invariants ---- *)
Lemma lane_init_max : forall init A, lane_inv_max init A 0 32 0 (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv_max. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [reflexivity|].
  intros j Hj. rewrite Znth_vgen by lia. apply MaxOf_empty. intros i. lia.
Qed.

Lemma lane_init_off_max : forall init A m off, 0 < m -> lane_inv_max init A 0 m off (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv_max. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [apply Z.mod_0_l; lia|].
  intros j Hj. rewrite Znth_vgen by lia. apply MaxOf_empty. intros i. lia.
Qed.

Lemma lane_step_max : forall m init A pos off V, 0 < m -> 0 <= off -> off + 16 <= m ->
  lane_inv_max init A pos m off V ->
  lane_inv_max init A (pos + m) m off (vgen (fun j => zmax (Znth j V 0) (Znth (pos + off + j) A 0)) 16).
Proof.
  intros m init A pos off V Hm Ho Hom [HL [Hp [Hpm HJ]]].
  unfold lane_inv_max. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [rewrite mod_shift by lia; exact Hpm|].
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MaxOf_ext; [|apply MaxOf_step with (p := pos + off + j); apply HJ; lia].
  intros i. simpl. rewrite (set_step m pos (off + j) i) by lia.
  assert (E : pos + off + j = pos + (off + j)) by lia. rewrite E. tauto.
Qed.

Lemma lane_merge_max : forall init A pos V0 V1,
  lane_inv_max init A pos 32 0 V0 -> lane_inv_max init A pos 32 16 V1 ->
  lane_inv_max init A pos 16 0 (vgen (fun j => zmax (Znth j V0 0) (Znth j V1 0)) 16).
Proof.
  intros init A pos V0 V1 [HL0 [Hp0 [Hm0 H0]]] [HL1 [Hp1 [Hm1 H1]]].
  unfold lane_inv_max. split; [apply Zlength_vgen; lia|]. split; [lia|]. split.
  { pose proof (Z.div_mod pos 32 ltac:(lia)) as Hd. rewrite Hm0 in Hd.
    replace pos with (0 + (2 * (pos / 32)) * 16) by lia. rewrite Z.mod_add by lia. reflexivity. }
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MaxOf_ext; [|apply MaxOf_comb; [apply (H0 j); lia | apply (H1 j); lia]].
  intros i. simpl. pose proof (mod_16_32 i j Hj) as M. try rewrite Z.add_0_l. tauto.
Qed.

(* ---- the 16-lane reduction tree (vpmax / vget_lane order of the NEON reduce) ---- *)
Definition tree16_max (V : list Z) : Z :=
  zmax (zmax (zmax (zmax (Znth 0 V 0) (Znth 1 V 0)) (zmax (Znth 2 V 0) (Znth 3 V 0)))
             (zmax (zmax (Znth 4 V 0) (Znth 5 V 0)) (zmax (Znth 6 V 0) (Znth 7 V 0))))
       (zmax (zmax (zmax (Znth 8 V 0) (Znth 9 V 0)) (zmax (Znth 10 V 0) (Znth 11 V 0)))
             (zmax (zmax (Znth 12 V 0) (Znth 13 V 0)) (zmax (Znth 14 V 0) (Znth 15 V 0)))).

Lemma lane_tree_max : forall init A pos V,
  lane_inv_max init A pos 16 0 V -> pos <= Zlength A -> tree16_max V = rmax_values init pos A.
Proof.
  intros init A pos V [HL [Hp [Hm HJ]]] Hpa.
  apply (MaxOf_uniq init A (fun i => 0 <= i < pos)); [|apply rmax_values_MaxOf; lia].
  assert (H : forall j, 0 <= j < 16 -> MaxOf init A (fun i => 0 <= i < pos /\ i mod 16 = j) (Znth j V 0)).
  { intros j Hj. pose proof (HJ j Hj) as G. unfold LaneMax in G. simpl in G. replace j with (0 + j) by lia. exact G. }
  unfold tree16_max.
  eapply MaxOf_ext; [|
  apply MaxOf_comb; [
    apply MaxOf_comb; [
      apply MaxOf_comb; [apply MaxOf_comb; [apply (H 0); lia | apply (H 1); lia] | apply MaxOf_comb; [apply (H 2); lia | apply (H 3); lia]]
    | apply MaxOf_comb; [apply MaxOf_comb; [apply (H 4); lia | apply (H 5); lia] | apply MaxOf_comb; [apply (H 6); lia | apply (H 7); lia]]]
  | apply MaxOf_comb; [
      apply MaxOf_comb; [apply MaxOf_comb; [apply (H 8); lia | apply (H 9); lia] | apply MaxOf_comb; [apply (H 10); lia | apply (H 11); lia]]
    | apply MaxOf_comb; [apply MaxOf_comb; [apply (H 12); lia | apply (H 13); lia] | apply MaxOf_comb; [apply (H 14); lia | apply (H 15); lia]]]]].
  intros i. simpl.
  pose proof (Z.mod_pos_bound i 16 ltac:(lia)) as B.
  pose proof (c16 (i mod 16) B) as C.
  split.
  - intros HH. repeat (destruct HH as [HH|HH]); lia.
  - intros HH. destruct C as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]]]]]]];
      pick.
Qed.

(* tail step: the new element extends the prefix extremum (the C conditional of the do-while body) *)
Lemma tail_step_max : forall init A n, 0 <= n -> n + 1 <= Zlength A ->
  (if (Z_lt_dec (rmax_values init n A) (Znth n A 0)) then Znth n A 0 else rmax_values init n A) = rmax_values init (n + 1) A.
Proof.
  intros. rewrite rmax_values_step by lia. unfold zmax.
  destruct (Z_lt_dec (rmax_values init n A) (Znth n A 0)); lia.
Qed.

(* ======== min ======== *)
(* r is the min of init and of A[i] over the index set S. *)
Definition MinOf (init : Z) (A : list Z) (S : Z -> Prop) (r : Z) : Prop :=
  r <= init /\ (forall i, S i -> r <= Znth i A 0) /\ (r = init \/ exists i, S i /\ Znth i A 0 = r).

(* Lane value r of a vector accumulating the strided class {i < pos | i mod m = c} (together with init). *)
Definition LaneMin (init : Z) (A : list Z) (pos m c : Z) (r : Z) : Prop :=
  MinOf init A (fun i => 0 <= i < pos /\ i mod m = c) r.

(* 16 lanes: lane j holds the class (off + j) modulo m; pos is a multiple of m. *)
Definition lane_inv_min (init : Z) (A : list Z) (pos m off : Z) (V : list Z) : Prop :=
  Zlength V = 16 /\ 0 <= pos /\ pos mod m = 0 /\
  forall j, 0 <= j < 16 -> LaneMin init A pos m (off + j) (Znth j V 0).

Lemma MinOf_ext : forall init A (S S' : Z -> Prop) r,
  (forall i, S i <-> S' i) -> MinOf init A S r -> MinOf init A S' r.
Proof.
  intros init A S S' r H [H1 [H2 H3]]. unfold MinOf. split; [exact H1|]. split.
  - intros i Hi. apply H2. apply H. exact Hi.
  - destruct H3 as [E | [i [Hi E]]]; [left; exact E|]. right. exists i. split; [apply H; exact Hi | exact E].
Qed.

Lemma MinOf_comb : forall init A (S1 S2 : Z -> Prop) r1 r2,
  MinOf init A S1 r1 -> MinOf init A S2 r2 -> MinOf init A (fun i => S1 i \/ S2 i) (zmin r1 r2).
Proof.
  intros init A S1 S2 r1 r2 [H1 [H2 H3]] [G1 [G2 G3]]. unfold zmin. split.
  - lia.
  - split.
    + intros i [Hi|Hi]; [pose proof (H2 i Hi) | pose proof (G2 i Hi)]; lia.
    + destruct (Z.min_spec r1 r2) as [[Hl Hm]|[Hl Hm]]; rewrite Hm;
      first [ (destruct G3 as [E | [i [Hi E]]]; [left; lia | right; exists i; split; [right; exact Hi | exact E]])
            | (destruct H3 as [E | [i [Hi E]]]; [left; lia | right; exists i; split; [left; exact Hi | exact E]]) ].
Qed.

Lemma MinOf_step : forall init A (S : Z -> Prop) r p,
  MinOf init A S r -> MinOf init A (fun i => S i \/ i = p) (zmin r (Znth p A 0)).
Proof.
  intros init A S r p [H1 [H2 H3]]. unfold zmin. split.
  - lia.
  - split.
    + intros i [Hi|Hi]; [pose proof (H2 i Hi) | subst i]; lia.
    + destruct (Z.min_spec r (Znth p A 0)) as [[Hl Hm]|[Hl Hm]]; rewrite Hm;
      first [ (right; exists p; split; [right; reflexivity | reflexivity])
            | (destruct H3 as [E | [i [Hi E]]]; [left; exact E | right; exists i; split; [left; exact Hi | exact E]]) ].
Qed.

Lemma MinOf_empty : forall init A (S : Z -> Prop), (forall i, ~ S i) -> MinOf init A S init.
Proof.
  intros init A S H. split; [lia|]. split; [intros i Hi; exfalso; apply (H i); exact Hi | left; reflexivity].
Qed.

Lemma MinOf_uniq : forall init A (S : Z -> Prop) r r', MinOf init A S r -> MinOf init A S r' -> r = r'.
Proof.
  intros init A S r r' [H1 [H2 H3]] [G1 [G2 G3]].
  destruct H3 as [E | [i [Hi E]]]; destruct G3 as [E' | [i' [Hi' E']]].
  - lia.
  - pose proof (H2 i' Hi'). lia.
  - pose proof (G2 i Hi). lia.
  - pose proof (G2 i Hi). pose proof (H2 i' Hi'). lia.
Qed.

(* ---- rmin_values as a MinOf over the prefix ---- *)
Lemma nr_fold_min_init : forall (l : list Z) init, rmin_fold init l <= init.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - lia.
  - specialize (IH (zmin init x)). unfold zmin in *. lia.
Qed.

Lemma nr_fold_min_elem : forall (l : list Z) init i, 0 <= i < Zlength l -> rmin_fold init l <= Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (nr_fold_min_init t (zmin init x)). unfold zmin in *. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma nr_fold_min_cases : forall (l : list Z) init,
  rmin_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmin_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - left. reflexivity.
  - destruct (IH (zmin init x)) as [E | [i [Hi E]]].
    + unfold zmin in *. destruct (Z.le_ge_cases init x) as [H|H];
      first [ (right; exists 0; split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|];
               rewrite Znth0_cons, E; lia)
            | (left; rewrite E; lia) ].
    + unfold zmin in *. right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rmin_values_MinOf : forall init n A, 0 <= n <= Zlength A ->
  MinOf init A (fun i => 0 <= i < n) (rmin_values init n A).
Proof.
  intros init n A Hn.
  assert (Hl : Zlength (sublist 0 n A) = n) by (rewrite Zlength_sublist by lia; lia).
  assert (Hv : rmin_values init n A = rmin_fold init (sublist 0 n A)) by reflexivity.
  rewrite Hv. split; [apply nr_fold_min_init|]. split.
  - intros i Hi. rewrite <- (Znth_sublist0 0 i n A) by lia. apply nr_fold_min_elem. lia.
  - destruct (nr_fold_min_cases (sublist 0 n A) init) as [E | [i [Hi E]]]; [left; exact E|].
    right. exists i. rewrite Hl in Hi. split; [lia|]. rewrite E. symmetry. apply Znth_sublist0. lia.
Qed.

Lemma rmin_values_step : forall init n A, 0 <= n -> n + 1 <= Zlength A ->
  rmin_values init (n + 1) A = zmin (rmin_values init n A) (Znth n A 0).
Proof.
  intros init n A H1 H2.
  apply (MinOf_uniq init A (fun i => 0 <= i < n + 1)); [apply rmin_values_MinOf; lia|].
  eapply MinOf_ext; [|apply MinOf_step with (S := fun i => 0 <= i < n) (p := n); apply rmin_values_MinOf; lia].
  intros i. simpl. lia.
Qed.

Lemma rmin_values_0 : forall init A, rmin_values init 0 A = init.
Proof. intros. reflexivity. Qed.

(* ---- lane invariants ---- *)
Lemma lane_init_min : forall init A, lane_inv_min init A 0 32 0 (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv_min. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [reflexivity|].
  intros j Hj. rewrite Znth_vgen by lia. apply MinOf_empty. intros i. lia.
Qed.

Lemma lane_init_off_min : forall init A m off, 0 < m -> lane_inv_min init A 0 m off (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv_min. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [apply Z.mod_0_l; lia|].
  intros j Hj. rewrite Znth_vgen by lia. apply MinOf_empty. intros i. lia.
Qed.

Lemma lane_step_min : forall m init A pos off V, 0 < m -> 0 <= off -> off + 16 <= m ->
  lane_inv_min init A pos m off V ->
  lane_inv_min init A (pos + m) m off (vgen (fun j => zmin (Znth j V 0) (Znth (pos + off + j) A 0)) 16).
Proof.
  intros m init A pos off V Hm Ho Hom [HL [Hp [Hpm HJ]]].
  unfold lane_inv_min. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [rewrite mod_shift by lia; exact Hpm|].
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MinOf_ext; [|apply MinOf_step with (p := pos + off + j); apply HJ; lia].
  intros i. simpl. rewrite (set_step m pos (off + j) i) by lia.
  assert (E : pos + off + j = pos + (off + j)) by lia. rewrite E. tauto.
Qed.

Lemma lane_merge_min : forall init A pos V0 V1,
  lane_inv_min init A pos 32 0 V0 -> lane_inv_min init A pos 32 16 V1 ->
  lane_inv_min init A pos 16 0 (vgen (fun j => zmin (Znth j V0 0) (Znth j V1 0)) 16).
Proof.
  intros init A pos V0 V1 [HL0 [Hp0 [Hm0 H0]]] [HL1 [Hp1 [Hm1 H1]]].
  unfold lane_inv_min. split; [apply Zlength_vgen; lia|]. split; [lia|]. split.
  { pose proof (Z.div_mod pos 32 ltac:(lia)) as Hd. rewrite Hm0 in Hd.
    replace pos with (0 + (2 * (pos / 32)) * 16) by lia. rewrite Z.mod_add by lia. reflexivity. }
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MinOf_ext; [|apply MinOf_comb; [apply (H0 j); lia | apply (H1 j); lia]].
  intros i. simpl. pose proof (mod_16_32 i j Hj) as M. try rewrite Z.add_0_l. tauto.
Qed.

(* ---- the 16-lane reduction tree (vpmin / vget_lane order of the NEON reduce) ---- *)
Definition tree16_min (V : list Z) : Z :=
  zmin (zmin (zmin (zmin (Znth 0 V 0) (Znth 1 V 0)) (zmin (Znth 2 V 0) (Znth 3 V 0)))
             (zmin (zmin (Znth 4 V 0) (Znth 5 V 0)) (zmin (Znth 6 V 0) (Znth 7 V 0))))
       (zmin (zmin (zmin (Znth 8 V 0) (Znth 9 V 0)) (zmin (Znth 10 V 0) (Znth 11 V 0)))
             (zmin (zmin (Znth 12 V 0) (Znth 13 V 0)) (zmin (Znth 14 V 0) (Znth 15 V 0)))).

Lemma lane_tree_min : forall init A pos V,
  lane_inv_min init A pos 16 0 V -> pos <= Zlength A -> tree16_min V = rmin_values init pos A.
Proof.
  intros init A pos V [HL [Hp [Hm HJ]]] Hpa.
  apply (MinOf_uniq init A (fun i => 0 <= i < pos)); [|apply rmin_values_MinOf; lia].
  assert (H : forall j, 0 <= j < 16 -> MinOf init A (fun i => 0 <= i < pos /\ i mod 16 = j) (Znth j V 0)).
  { intros j Hj. pose proof (HJ j Hj) as G. unfold LaneMin in G. simpl in G. replace j with (0 + j) by lia. exact G. }
  unfold tree16_min.
  eapply MinOf_ext; [|
  apply MinOf_comb; [
    apply MinOf_comb; [
      apply MinOf_comb; [apply MinOf_comb; [apply (H 0); lia | apply (H 1); lia] | apply MinOf_comb; [apply (H 2); lia | apply (H 3); lia]]
    | apply MinOf_comb; [apply MinOf_comb; [apply (H 4); lia | apply (H 5); lia] | apply MinOf_comb; [apply (H 6); lia | apply (H 7); lia]]]
  | apply MinOf_comb; [
      apply MinOf_comb; [apply MinOf_comb; [apply (H 8); lia | apply (H 9); lia] | apply MinOf_comb; [apply (H 10); lia | apply (H 11); lia]]
    | apply MinOf_comb; [apply MinOf_comb; [apply (H 12); lia | apply (H 13); lia] | apply MinOf_comb; [apply (H 14); lia | apply (H 15); lia]]]]].
  intros i. simpl.
  pose proof (Z.mod_pos_bound i 16 ltac:(lia)) as B.
  pose proof (c16 (i mod 16) B) as C.
  split.
  - intros HH. repeat (destruct HH as [HH|HH]); lia.
  - intros HH. destruct C as [C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|[C|C]]]]]]]]]]]]]]];
      pick.
Qed.

(* tail step: the new element extends the prefix extremum (the C conditional of the do-while body) *)
Lemma tail_step_min : forall init A n, 0 <= n -> n + 1 <= Zlength A ->
  (if (Z_lt_dec (Znth n A 0) (rmin_values init n A)) then Znth n A 0 else rmin_values init n A) = rmin_values init (n + 1) A.
Proof.
  intros. rewrite rmin_values_step by lia. unfold zmin.
  destruct (Z_lt_dec (Znth n A 0) (rmin_values init n A)); lia.
Qed.

(* ---- s8 x max: ranges ---- *)
Lemma lane_inv_range_s8_max : forall init A pos m off V j,
  lane_inv_max init A pos m off V -> -128 <= init <= 127 -> s8_list A pos -> 0 <= j < 16 ->
  -128 <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i Hi1). lia.
Qed.

Lemma rmax_values_range_s8 : forall init n A,
  0 <= n <= Zlength A -> -128 <= init <= 127 -> s8_list A n ->
  -128 <= rmax_values init n A <= 127.
Proof.
  intros init n A Hn Hi HA.
  pose proof (rmax_values_MaxOf init n A Hn) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i ltac:(lia)). lia.
Qed.

(* ---- s8 x min: ranges ---- *)
Lemma lane_inv_range_s8_min : forall init A pos m off V j,
  lane_inv_min init A pos m off V -> -128 <= init <= 127 -> s8_list A pos -> 0 <= j < 16 ->
  -128 <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i Hi1). lia.
Qed.

Lemma rmin_values_range_s8 : forall init n A,
  0 <= n <= Zlength A -> -128 <= init <= 127 -> s8_list A n ->
  -128 <= rmin_values init n A <= 127.
Proof.
  intros init n A Hn Hi HA.
  pose proof (rmin_values_MinOf init n A Hn) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i ltac:(lia)). lia.
Qed.

(* ---- u8 x max: ranges ---- *)
Lemma lane_inv_range_u8_max : forall init A pos m off V j,
  lane_inv_max init A pos m off V -> 0 <= init <= 255 -> u8_list A pos -> 0 <= j < 16 ->
  0 <= Znth j V 0 <= 255.
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i Hi1). lia.
Qed.

Lemma rmax_values_range_u8 : forall init n A,
  0 <= n <= Zlength A -> 0 <= init <= 255 -> u8_list A n ->
  0 <= rmax_values init n A <= 255.
Proof.
  intros init n A Hn Hi HA.
  pose proof (rmax_values_MaxOf init n A Hn) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i ltac:(lia)). lia.
Qed.

(* ---- u8 x min: ranges ---- *)
Lemma lane_inv_range_u8_min : forall init A pos m off V j,
  lane_inv_min init A pos m off V -> 0 <= init <= 255 -> u8_list A pos -> 0 <= j < 16 ->
  0 <= Znth j V 0 <= 255.
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i Hi1). lia.
Qed.

Lemma rmin_values_range_u8 : forall init n A,
  0 <= n <= Zlength A -> 0 <= init <= 255 -> u8_list A n ->
  0 <= rmin_values init n A <= 255.
Proof.
  intros init n A Hn Hi HA.
  pose proof (rmin_values_MinOf init n A Hn) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i ltac:(lia)). lia.
Qed.

