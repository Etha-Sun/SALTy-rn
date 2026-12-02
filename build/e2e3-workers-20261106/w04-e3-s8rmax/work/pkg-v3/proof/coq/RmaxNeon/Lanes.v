(* Lane algebra for the NEON s8-rmax kernel proof: strided-class maxima, loop steps, merge and reduction tree. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Require Import SetsClass.SetsClass. Import SetsNotation.
Require Import Logic.LogicGenerator.demo932.Interface.
Local Open Scope sets.
Local Open Scope string_scope.
From RmaxSpec Require Import RmaxSpec.
From RmaxNeon Require Import Model.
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

(* ---- MaxOf algebra ---- *)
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
  - pose proof (Z.le_max_l r1 r2). lia.
  - split.
    + intros i [Hi|Hi]; [pose proof (H2 i Hi) | pose proof (G2 i Hi)]; pose proof (Z.le_max_l r1 r2); pose proof (Z.le_max_r r1 r2); lia.
    + destruct (Z.max_spec r1 r2) as [[Hl Hm]|[Hl Hm]]; rewrite Hm.
      * destruct G3 as [E | [i [Hi E]]]; [left; lia | right; exists i; split; [right; exact Hi | exact E]].
      * destruct H3 as [E | [i [Hi E]]]; [left; exact E | right; exists i; split; [left; exact Hi | exact E]].
Qed.

Lemma MaxOf_step : forall init A (S : Z -> Prop) r p,
  MaxOf init A S r -> MaxOf init A (fun i => S i \/ i = p) (zmax r (Znth p A 0)).
Proof.
  intros init A S r p [H1 [H2 H3]]. unfold zmax. split.
  - pose proof (Z.le_max_l r (Znth p A 0)). lia.
  - split.
    + intros i [Hi|Hi]; pose proof (Z.le_max_l r (Znth p A 0)); pose proof (Z.le_max_r r (Znth p A 0)).
      * pose proof (H2 i Hi). lia.
      * subst i. lia.
    + destruct (Z.max_spec r (Znth p A 0)) as [[Hl Hm]|[Hl Hm]]; rewrite Hm.
      * right. exists p. split; [right; reflexivity | reflexivity].
      * destruct H3 as [E | [i [Hi E]]]; [left; exact E | right; exists i; split; [left; exact Hi | exact E]].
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
Lemma nr_fold_ge_init : forall (l : list Z) init, init <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - lia.
  - specialize (IH (zmax init x)). pose proof (Z.le_max_l init x). unfold zmax in *. lia.
Qed.

Lemma nr_fold_ge_elem : forall (l : list Z) init i, 0 <= i < Zlength l -> Znth i l 0 <= rmax_fold init l.
Proof.
  induction l as [|x t IH]; intros init i Hi.
  - rewrite Zlength_nil in Hi. lia.
  - rewrite Zlength_cons in Hi. simpl.
    destruct (Z.eq_dec i 0) as [->|Hne].
    + rewrite Znth0_cons. pose proof (nr_fold_ge_init t (zmax init x)). unfold zmax in *. lia.
    + rewrite Znth_cons by lia. apply IH. lia.
Qed.

Lemma nr_fold_cases : forall (l : list Z) init,
  rmax_fold init l = init \/ exists i, 0 <= i < Zlength l /\ rmax_fold init l = Znth i l 0.
Proof.
  induction l as [|x t IH]; intros init; simpl.
  - left. reflexivity.
  - destruct (IH (zmax init x)) as [E | [i [Hi E]]].
    + unfold zmax in *. destruct (Z.le_ge_cases init x) as [H|H].
      * right. exists 0. split; [rewrite Zlength_cons; pose proof (Zlength_nonneg t); lia|].
        rewrite Znth0_cons, E. lia.
      * left. rewrite E. lia.
    + unfold zmax in *. right. exists (i + 1). split; [rewrite Zlength_cons; lia|].
      rewrite E. rewrite Znth_cons by lia. replace (i + 1 - 1) with i by lia. reflexivity.
Qed.

Lemma rmax_values_MaxOf : forall init n A, 0 <= n <= Zlength A ->
  MaxOf init A (fun i => 0 <= i < n) (rmax_values init n A).
Proof.
  intros init n A Hn.
  assert (Hl : Zlength (sublist 0 n A) = n) by (rewrite Zlength_sublist by lia; lia).
  assert (Hv : rmax_values init n A = rmax_fold init (sublist 0 n A)) by reflexivity.
  rewrite Hv. split; [apply nr_fold_ge_init|]. split.
  - intros i Hi. rewrite <- (Znth_sublist0 0 i n A) by lia. apply nr_fold_ge_elem. lia.
  - destruct (nr_fold_cases (sublist 0 n A) init) as [E | [i [Hi E]]]; [left; exact E|].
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

(* ---- lane invariants ---- *)
Lemma lane_init : forall init A, lane_inv init A 0 32 0 (vgen (fun _ => init) 16).
Proof.
  intros. unfold lane_inv. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [reflexivity|].
  intros j Hj. rewrite Znth_vgen by lia. apply MaxOf_empty. intros i. lia.
Qed.

Lemma lane_step : forall m init A pos off V, 0 < m -> 0 <= off -> off + 16 <= m ->
  lane_inv init A pos m off V ->
  lane_inv init A (pos + m) m off (vgen (fun j => zmax (Znth j V 0) (Znth (pos + off + j) A 0)) 16).
Proof.
  intros m init A pos off V Hm Ho Hom [HL [Hp [Hpm HJ]]].
  unfold lane_inv. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [rewrite mod_shift by lia; exact Hpm|].
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MaxOf_ext; [|apply MaxOf_step with (p := pos + off + j); apply HJ; lia].
  intros i. simpl. rewrite (set_step m pos (off + j) i) by lia.
  assert (E : pos + off + j = pos + (off + j)) by lia. rewrite E. tauto.
Qed.

Lemma lane_merge : forall init A pos V0 V1,
  lane_inv init A pos 32 0 V0 -> lane_inv init A pos 32 16 V1 ->
  lane_inv init A pos 16 0 (vgen (fun j => zmax (Znth j V0 0) (Znth j V1 0)) 16).
Proof.
  intros init A pos V0 V1 [HL0 [Hp0 [Hm0 H0]]] [HL1 [Hp1 [Hm1 H1]]].
  unfold lane_inv. split; [apply Zlength_vgen; lia|]. split; [lia|]. split.
  { pose proof (Z.div_mod pos 32 ltac:(lia)) as Hd. rewrite Hm0 in Hd.
    replace pos with (0 + (2 * (pos / 32)) * 16) by lia. rewrite Z.mod_add by lia. reflexivity. }
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MaxOf_ext; [|apply MaxOf_comb; [apply (H0 j); lia | apply (H1 j); lia]].
  intros i. simpl. pose proof (mod_16_32 i j Hj) as M. try rewrite Z.add_0_l. tauto.
Qed.

Lemma c16 : forall r, 0 <= r < 16 -> r=0\/r=1\/r=2\/r=3\/r=4\/r=5\/r=6\/r=7\/r=8\/r=9\/r=10\/r=11\/r=12\/r=13\/r=14\/r=15.
Proof. intros r H. lia. Qed.

(* ---- the 16-lane reduction tree (vpmax / vget_lane order of the NEON reduce) ---- *)
Definition tree16 (V : list Z) : Z :=
  zmax (zmax (zmax (zmax (Znth 0 V 0) (Znth 1 V 0)) (zmax (Znth 2 V 0) (Znth 3 V 0)))
             (zmax (zmax (Znth 4 V 0) (Znth 5 V 0)) (zmax (Znth 6 V 0) (Znth 7 V 0))))
       (zmax (zmax (zmax (Znth 8 V 0) (Znth 9 V 0)) (zmax (Znth 10 V 0) (Znth 11 V 0)))
             (zmax (zmax (Znth 12 V 0) (Znth 13 V 0)) (zmax (Znth 14 V 0) (Znth 15 V 0)))).

Ltac pick := first [ solve [split; lia] | (left; pick) | (right; pick) ].

Lemma lane_tree : forall init A pos V,
  lane_inv init A pos 16 0 V -> pos <= Zlength A -> tree16 V = rmax_values init pos A.
Proof.
  intros init A pos V [HL [Hp [Hm HJ]]] Hpa.
  apply (MaxOf_uniq init A (fun i => 0 <= i < pos)); [|apply rmax_values_MaxOf; lia].
  assert (H : forall j, 0 <= j < 16 -> MaxOf init A (fun i => 0 <= i < pos /\ i mod 16 = j) (Znth j V 0)).
  { intros j Hj. pose proof (HJ j Hj) as G. unfold LaneMax in G. simpl in G. replace j with (0 + j) by lia. exact G. }
  unfold tree16.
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

(* tail step: the new element extends the prefix maximum *)
Lemma tail_step : forall init A n, 0 <= n -> n + 1 <= Zlength A ->
  (if Z_lt_dec (rmax_values init n A) (Znth n A 0) then Znth n A 0 else rmax_values init n A) = rmax_values init (n + 1) A.
Proof.
  intros. rewrite rmax_values_step by lia. unfold zmax.
  destruct (Z_lt_dec (rmax_values init n A) (Znth n A 0)); lia.
Qed.

(* ---- packed int8x8_t round trip: lane8 (pack8 m0..m7) k = mk for int8 mk ---- *)
Lemma lane8_range : forall w k, -128 <= lane8 w k <= 127.
Proof.
  intros. unfold lane8.
  pose proof (signed_Lastnbits_range (Z.shiftr w (8 * k)) 8 ltac:(lia)) as H.
  replace (2 ^ (8 - 1)) with 128 in H by reflexivity. lia.
Qed.

Lemma signed8_unsigned8 : forall m, -128 <= m <= 127 -> signed_last_nbits (unsigned_last_nbits m 8) 8 = m.
Proof.
  intros m H. unfold signed_last_nbits, unsigned_last_nbits.
  rewrite Z.mod_mod by (compute; lia).
  replace (2 ^ 8) with 256 by reflexivity. replace (2 ^ (8 - 1)) with 128 by reflexivity.
  destruct (Z_lt_ge_dec m 0) as [Hn|Hn].
  - assert (E : m mod 256 = m + 256) by (replace m with ((m + 256) + (-1) * 256) at 1 by lia; rewrite Z.mod_add by lia; apply Z.mod_small; lia).
    rewrite E. destruct (compcert.lib.Coqlib.zlt (m + 256) 128); lia.
  - rewrite Z.mod_small by lia. destruct (compcert.lib.Coqlib.zlt m 128); lia.
Qed.

Lemma lane8_cons0 : forall u R, 0 <= u < 256 -> lane8 (u + 256 * R) 0 = signed_last_nbits u 8.
Proof.
  intros u R H. unfold lane8. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r.
  unfold signed_last_nbits. replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lane8_consS : forall u R k, 0 <= u < 256 -> 1 <= k -> lane8 (u + 256 * R) k = lane8 R (k - 1).
Proof.
  intros u R k H Hk. unfold lane8.
  replace (8 * k) with (8 + 8 * (k - 1)) by lia.
  rewrite <- (Z.shiftr_shiftr (u + 256 * R) 8 (8 * (k - 1))) by lia.
  f_equal. f_equal.
  rewrite Z.shiftr_div_pow2 by lia.
  replace (2 ^ 8) with 256 by reflexivity.
  replace (u + 256 * R) with (u + R * 256) by lia. rewrite Z.div_add by lia.
  rewrite (Z.div_small u 256) by lia. lia.
Qed.

Lemma lane8_last : forall m, -128 <= m <= 127 -> lane8 (unsigned_last_nbits m 8) 0 = m.
Proof.
  intros m H. unfold lane8. replace (8 * 0) with 0 by lia. rewrite Z.shiftr_0_r. apply signed8_unsigned8. exact H.
Qed.

Ltac nfk := match goal with |- context[lane8 _ ?e] => let e' := eval vm_compute in e in progress change e with e' end.

Lemma lane8_pack8 : forall m0 m1 m2 m3 m4 m5 m6 m7,
  -128 <= m0 <= 127 -> -128 <= m1 <= 127 -> -128 <= m2 <= 127 -> -128 <= m3 <= 127 ->
  -128 <= m4 <= 127 -> -128 <= m5 <= 127 -> -128 <= m6 <= 127 -> -128 <= m7 <= 127 ->
  lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 0 = m0 /\ lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 1 = m1 /\
  lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 2 = m2 /\ lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 3 = m3 /\
  lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 4 = m4 /\ lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 5 = m5 /\
  lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 6 = m6 /\ lane8 (pack8 m0 m1 m2 m3 m4 m5 m6 m7) 7 = m7.
Proof.
  intros m0 m1 m2 m3 m4 m5 m6 m7 H0 H1 H2 H3 H4 H5 H6 H7.
  unfold pack8.
  assert (U : forall m, 0 <= unsigned_last_nbits m 8 < 256).
  { intros m. pose proof (unsigned_Lastnbits_range m 8 ltac:(lia)) as H. replace (2 ^ 8) with 256 in H by reflexivity. exact H. }
  pose proof (U m0) as U0. pose proof (U m1) as U1. pose proof (U m2) as U2. pose proof (U m3) as U3.
  pose proof (U m4) as U4. pose proof (U m5) as U5. pose proof (U m6) as U6.
  repeat split.
  - rewrite lane8_cons0 by exact U0. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U1; try exact U0; lia). try nfk. rewrite lane8_cons0 by exact U1. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). try nfk.
    rewrite lane8_cons0 by exact U2. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). rewrite lane8_consS by (try exact U2; lia). try nfk.
    rewrite lane8_cons0 by exact U3. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). rewrite lane8_consS by (try exact U2; lia).
    rewrite lane8_consS by (try exact U3; lia). try nfk.
    rewrite lane8_cons0 by exact U4. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). rewrite lane8_consS by (try exact U2; lia).
    rewrite lane8_consS by (try exact U3; lia). rewrite lane8_consS by (try exact U4; lia). try nfk.
    rewrite lane8_cons0 by exact U5. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). rewrite lane8_consS by (try exact U2; lia).
    rewrite lane8_consS by (try exact U3; lia). rewrite lane8_consS by (try exact U4; lia). rewrite lane8_consS by (try exact U5; lia). try nfk.
    rewrite lane8_cons0 by exact U6. apply signed8_unsigned8. lia.
  - rewrite lane8_consS by (try exact U0; lia). rewrite lane8_consS by (try exact U1; lia). rewrite lane8_consS by (try exact U2; lia).
    rewrite lane8_consS by (try exact U3; lia). rewrite lane8_consS by (try exact U4; lia). rewrite lane8_consS by (try exact U5; lia).
    rewrite lane8_consS by (try exact U6; lia). try nfk.
    apply lane8_last. lia.
Qed.

(* ---- int8 range facts from the byte array ---- *)
Lemma full_elem_range_core : forall x n l i, 0 <= i < n ->
  CharArray.full x n l |-- “ -128 <= Znth i l 0 <= 127 ”.
Proof.
  intros.
  sep_apply (CharArray.full_split_to_missing_i x i n l 0); [| lia].
  prop_apply store_char_range. Intros.
  change Byte.min_signed with (-128) in *; change Byte.max_signed with 127 in *.
  entailer!.
Qed.

Lemma full_elem_range : forall x n l i, 0 <= i < n ->
  CharArray.full x n l |-- “ -128 <= Znth i l 0 <= 127 ” && CharArray.full x n l.
Proof.
  intros.
  prop_apply (full_elem_range_core x n l i H). Intros.
  entailer!.
Qed.

Lemma full_all_range : forall x n l,
  CharArray.full x n l |-- “ int8_list l n ”.
Proof.
  intros.
  unfold derivable1, coq_prop, int8_list.
  intros s Hs i Hi.
  exact (full_elem_range_core x n l i Hi s Hs).
Qed.

Lemma full_all_range_keep : forall x n l,
  CharArray.full x n l |-- “ int8_list l n ” && CharArray.full x n l.
Proof.
  intros.
  prop_apply (full_all_range x n l). Intros.
  entailer!.
Qed.

Lemma lane_inv_range : forall init A pos m off V j,
  lane_inv init A pos m off V -> -128 <= init <= 127 -> int8_list A pos -> 0 <= j < 16 ->
  -128 <= Znth j V 0 <= 127.
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i Hi1). lia.
Qed.

Lemma rmax_values_range : forall init n A,
  0 <= n <= Zlength A -> -128 <= init <= 127 -> int8_list A n ->
  -128 <= rmax_values init n A <= 127.
Proof.
  intros init n A Hn Hi HA.
  pose proof (rmax_values_MaxOf init n A Hn) as [Hlo [Hhi Hcase]].
  destruct Hcase as [E|[i [[Hi1 Hi2] E]]].
  - rewrite E. lia.
  - pose proof (HA i ltac:(lia)). lia.
Qed.
