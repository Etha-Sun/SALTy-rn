(* Lane algebra for the NEON f32 rmax u16-acc4 kernel: strided-class maxima, loop step, merge, tail reduction.
   Values are 32-bit patterns; all step lemmas assume NaN-free data (the VEKTO-C candidate condition). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From RmaxF32 Require Import LaneBase Core.
From NeonLib Require Import NeonLanes.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition LaneMax (init : Z) (A : list Z) (pos m c r : Z) : Prop :=
  MaxOf init A (fun i => 0 <= i < pos /\ i mod m = c) r.

Definition lane_inv4 (init : Z) (A : list Z) (pos m off : Z) (V : list Z) : Prop :=
  Zlength V = 4 /\ 0 <= pos /\ pos mod m = 0 /\
  forall j, 0 <= j < 4 -> LaneMax init A pos m (off + j) (Znth j V 0).

Definition ok (z : Z) : Prop := inrange z /\ isnanb z = false.

Lemma ok_kmax : forall a b, ok a -> ok b -> ok (kmax a b).
Proof.
  intros a b [Ha Na] [Hb Nb]. destruct (kmax_cases a b) as [E|E]; rewrite E; split; assumption.
Qed.

Lemma ok_fmax : forall a b, ok a -> ok b -> neon_fmax a b = kmax a b /\ ok (neon_fmax a b).
Proof.
  intros a b Ha Hb. assert (E : neon_fmax a b = kmax a b) by (apply neon_fmax_nn; [apply Ha | apply Hb]).
  rewrite E. split; [reflexivity | apply ok_kmax; assumption].
Qed.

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

Lemma lane_init : forall init A, lane_inv4 init A 0 16 0 (vgen 4 (fun _ => init)).
Proof.
  intros. unfold lane_inv4. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [reflexivity|].
  intros j Hj. rewrite Znth_vgen by lia. unfold LaneMax. apply MaxOf_empty. intros i. lia.
Qed.

Lemma lane_init_gen : forall init A m off V,
  0 < m -> Zlength V = 4 -> (forall j, 0 <= j < 4 -> Znth j V 0 = init) -> lane_inv4 init A 0 m off V.
Proof.
  intros init A m off V Hm HL H. unfold lane_inv4. split; [exact HL|]. split; [lia|]. split; [apply Zmod_0_l|].
  intros j Hj. rewrite H by exact Hj. unfold LaneMax. apply MaxOf_empty. intros i. lia.
Qed.

Lemma lane_ok : forall init A pos m off V j,
  lane_inv4 init A pos m off V -> ok init -> (forall i, 0 <= i < pos -> ok (Znth i A 0)) -> 0 <= j < 4 ->
  ok (Znth j V 0).
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as [_ [_ [E | [i [[Hi1 Hi2] E]]]]].
  - rewrite E. exact Hi.
  - rewrite E. apply HA. exact Hi1.
Qed.

Lemma lane_step : forall m init A pos off V, 0 < m -> 0 <= off -> off + 4 <= m ->
  (forall i, 0 <= i < pos + m -> ok (Znth i A 0)) -> ok init ->
  lane_inv4 init A pos m off V ->
  lane_inv4 init A (pos + m) m off (vgen 4 (fun j => neon_fmax (Znth j V 0) (Znth (pos + off + j) A 0))).
Proof.
  intros m init A pos off V Hm Ho Hom HA Hi HV.
  pose proof HV as [HL [Hp [Hpm HJ]]].
  unfold lane_inv4. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [rewrite mod_shift by lia; exact Hpm|].
  intros j Hj. rewrite Znth_vgen by lia.
  assert (Hv : ok (Znth j V 0)) by (eapply lane_ok; [exact HV | exact Hi | intros i Hi'; apply HA; lia | exact Hj]).
  assert (Ha : ok (Znth (pos + off + j) A 0)) by (apply HA; lia).
  rewrite (proj1 (ok_fmax _ _ Hv Ha)).
  unfold LaneMax.
  eapply MaxOf_ext; [|apply MaxOf_step with (p := pos + off + j); apply HJ; lia].
  intros i. simpl. rewrite (set_step m pos (off + j) i) by lia.
  assert (E : pos + off + j = pos + (off + j)) by lia. rewrite E. tauto.
Qed.

Lemma mod4_16 : forall r j, 0 <= r < 16 -> 0 <= j < 4 ->
  (r mod 4 = j <-> (r = j \/ r = 4 + j \/ r = 8 + j \/ r = 12 + j)).
Proof.
  intros r j Hr Hj. pose proof (Z.div_mod r 4 ltac:(lia)) as D. pose proof (Z.mod_pos_bound r 4 ltac:(lia)) as B.
  assert (Q : r / 4 = 0 \/ r / 4 = 1 \/ r / 4 = 2 \/ r / 4 = 3) by lia.
  destruct Q as [Q|[Q|[Q|Q]]]; rewrite Q in D; lia.
Qed.

Lemma mod_16_4 : forall i, i mod 4 = (i mod 16) mod 4.
Proof.
  intros i. replace i with (i mod 16 + (4 * (i / 16)) * 4) at 1 by (pose proof (Z.div_mod i 16 ltac:(lia)); lia).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

Lemma lane_merge4 : forall init A pos V0 V1 V2 V3,
  lane_inv4 init A pos 16 0 V0 -> lane_inv4 init A pos 16 4 V1 ->
  lane_inv4 init A pos 16 8 V2 -> lane_inv4 init A pos 16 12 V3 ->
  ok init -> (forall i, 0 <= i < pos -> ok (Znth i A 0)) ->
  lane_inv4 init A pos 4 0
    (vgen 4 (fun j => neon_fmax (neon_fmax (Znth j V0 0) (Znth j V1 0)) (neon_fmax (Znth j V2 0) (Znth j V3 0)))).
Proof.
  intros init A pos V0 V1 V2 V3 H0 H1 H2 H3 Hi HA.
  pose proof H0 as [HL0 [Hp0 [Hm0 J0]]]. pose proof H1 as [HL1 [_ [_ J1]]].
  pose proof H2 as [HL2 [_ [_ J2]]]. pose proof H3 as [HL3 [_ [_ J3]]].
  unfold lane_inv4. split; [apply Zlength_vgen; lia|]. split; [lia|]. split.
  { pose proof (Z.div_mod pos 16 ltac:(lia)) as Hd. rewrite Hm0 in Hd.
    replace pos with (0 + (4 * (pos / 16)) * 4) by lia. rewrite Z.mod_add by lia. reflexivity. }
  intros j Hj.
  assert (O0 := lane_ok _ _ _ _ _ _ j H0 Hi HA Hj). assert (O1 := lane_ok _ _ _ _ _ _ j H1 Hi HA Hj).
  assert (O2 := lane_ok _ _ _ _ _ _ j H2 Hi HA Hj). assert (O3 := lane_ok _ _ _ _ _ _ j H3 Hi HA Hj).
  rewrite Znth_vgen by lia.
  rewrite (proj1 (ok_fmax _ _ O0 O1)), (proj1 (ok_fmax _ _ O2 O3)).
  rewrite (proj1 (ok_fmax _ _ (ok_kmax _ _ O0 O1) (ok_kmax _ _ O2 O3))).
  unfold LaneMax.
  eapply MaxOf_ext; [|apply MaxOf_comb; apply MaxOf_comb; [apply (J0 j); lia | apply (J1 j); lia | apply (J2 j); lia | apply (J3 j); lia]].
  intros i. cbv beta.
  pose proof (Z.mod_pos_bound i 16 ltac:(lia)) as B.
  pose proof (mod4_16 (i mod 16) j B Hj) as M. rewrite <- mod_16_4 in M. try rewrite Z.add_0_l in *.
  destruct M as [M1 M2]. split.
  - intros H. destruct H as [[[Ha Hb]|[Ha Hb]]|[[Ha Hb]|[Ha Hb]]]; (split; [lia|]); apply M2; [left | right; left | right; right; left | right; right; right]; lia.
  - intros [Ha Hb]. specialize (M1 Hb). destruct M1 as [M1|[M1|[M1|M1]]]; [left; left | left; right | right; left | right; right]; (split; [lia | lia]).
Qed.

(* ---- tail reduction ---- *)
Lemma lane_class_cover : forall pos i, 0 <= i < pos -> i mod 4 = 0 \/ i mod 4 = 1 \/ i mod 4 = 2 \/ i mod 4 = 3.
Proof. intros. pose proof (Z.mod_pos_bound i 4 ltac:(lia)). lia. Qed.

Lemma lane32_pk0 : forall x y, ok x -> ok y -> lane32 (pack32 x y) 0 = x.
Proof. intros x y [Hx _] [Hy _]. apply lane32_pack32_0; assumption. Qed.
Lemma lane32_pk1 : forall x y, ok x -> ok y -> lane32 (pack32 x y) 1 = y.
Proof. intros x y [Hx _] [Hy _]. apply lane32_pack32_1; assumption. Qed.

Lemma ok_fmax' : forall a b, ok a -> ok b -> ok (neon_fmax a b).
Proof. intros. apply (proj2 (ok_fmax a b H H0)). Qed.

Ltac okk := first [assumption | (apply ok_fmax'; okk) | (apply ok_kmax; okk)].

Ltac nolane x := lazymatch x with context[lane32 _ _] => fail | _ => idtac end.

Ltac tnorm :=
  repeat first
    [ match goal with |- context[lane32 (pack32 ?x ?y) 0] =>
        nolane x; nolane y; rewrite (lane32_pk0 x y ltac:(okk) ltac:(okk)) end
    | match goal with |- context[lane32 (pack32 ?x ?y) 1] =>
        nolane x; nolane y; rewrite (lane32_pk1 x y ltac:(okk) ltac:(okk)) end
    | match goal with |- context[neon_fmax ?a ?b] =>
        nolane a; nolane b; rewrite (proj1 (ok_fmax a b ltac:(okk) ltac:(okk))) end ].

Lemma tail0 : forall (v0 v1 v2 v3 : Z) (A : list Z) (pos : Z), ok v0 -> ok v1 -> ok v2 -> ok v3 ->
  tail_red v0 v1 v2 v3 A pos 0 = kmax (kmax v0 v2) (kmax v1 v3).
Proof. intros v0 v1 v2 v3 A pos O0 O1 O2 O3. unfold tail_red, tl_d, tl_c, tl_b, tl_a. cbn. try rewrite Z.add_0_r. tnorm. reflexivity. Qed.

Lemma tail1 : forall (v0 v1 v2 v3 : Z) (A : list Z) (pos : Z), ok v0 -> ok v1 -> ok v2 -> ok v3 ->
  ok (Znth pos A 0) ->
  tail_red v0 v1 v2 v3 A pos 1 = kmax (kmax (kmax v0 v2) (kmax v1 v3)) (Znth pos A 0).
Proof. intros v0 v1 v2 v3 A pos O0 O1 O2 O3. intros P0. unfold tail_red, tl_d, tl_c, tl_b, tl_a. cbn. try rewrite Z.add_0_r. tnorm. reflexivity. Qed.

Lemma tail2 : forall (v0 v1 v2 v3 : Z) (A : list Z) (pos : Z), ok v0 -> ok v1 -> ok v2 -> ok v3 ->
  ok (Znth pos A 0) -> ok (Znth (pos + 1) A 0) ->
  tail_red v0 v1 v2 v3 A pos 2 =
    kmax (kmax (kmax v0 v2) (Znth pos A 0)) (kmax (kmax v1 v3) (Znth (pos + 1) A 0)).
Proof. intros v0 v1 v2 v3 A pos O0 O1 O2 O3. intros P0 P1. unfold tail_red, tl_d, tl_c, tl_b, tl_a. cbn. try rewrite Z.add_0_r. tnorm. reflexivity. Qed.

Lemma tail3 : forall (v0 v1 v2 v3 : Z) (A : list Z) (pos : Z), ok v0 -> ok v1 -> ok v2 -> ok v3 ->
  ok (Znth pos A 0) -> ok (Znth (pos + 1) A 0) -> ok (Znth (pos + 2) A 0) ->
  tail_red v0 v1 v2 v3 A pos 3 =
    kmax (kmax (kmax (kmax v0 v2) (Znth pos A 0)) (kmax (kmax v1 v3) (Znth (pos + 1) A 0))) (Znth (pos + 2) A 0).
Proof. intros v0 v1 v2 v3 A pos O0 O1 O2 O3. intros P0 P1 P2. unfold tail_red, tl_d, tl_c, tl_b, tl_a. cbn. try rewrite Z.add_0_r. tnorm. reflexivity. Qed.

Ltac pick := first [ solve [split; lia] | solve [lia] | (left; pick) | (right; pick) ].

Ltac setiff :=
  intros i; cbv beta; split;
  [ intros H; repeat match goal with H0 : _ \/ _ |- _ => destruct H0 end; lia
  | intros H; pose proof (Z.mod_pos_bound i 4 ltac:(lia)) as Bd;
    assert (Hcc : i mod 4 = 0 \/ i mod 4 = 1 \/ i mod 4 = 2 \/ i mod 4 = 3) by lia;
    destruct Hcc as [Hcc|[Hcc|[Hcc|Hcc]]]; pick ].

Lemma tail_final : forall init A pos cnt V,
  lane_inv4 init A pos 4 0 V -> ok init -> 0 <= cnt < 4 -> pos + cnt <= Zlength A ->
  (forall i, 0 <= i < pos + cnt -> ok (Znth i A 0)) ->
  tail_red (Znth 0 V 0) (Znth 1 V 0) (Znth 2 V 0) (Znth 3 V 0) A pos cnt = rmax_bits init (pos + cnt) A.
Proof.
  intros init A pos cnt V HV Hi Hc Hl HA.
  pose proof HV as [HL [Hp [Hm HJ]]].
  assert (Hpa : forall i, 0 <= i < pos -> ok (Znth i A 0)) by (intros i Hi'; apply HA; lia).
  assert (O : forall j, 0 <= j < 4 -> ok (Znth j V 0)) by (intros j Hj; eapply lane_ok; [exact HV | exact Hi | exact Hpa | exact Hj]).
  assert (M : forall j, 0 <= j < 4 -> MaxOf init A (fun i => 0 <= i < pos /\ i mod 4 = j) (Znth j V 0)).
  { intros j Hj. pose proof (HJ j Hj) as G. unfold LaneMax in G. rewrite Z.add_0_l in G. exact G. }
  pose proof (O 0 ltac:(lia)) as O0. pose proof (O 1 ltac:(lia)) as O1.
  pose proof (O 2 ltac:(lia)) as O2. pose proof (O 3 ltac:(lia)) as O3.
  assert (Hrng : forall i, 0 <= i < pos + cnt -> inrange (Znth i A 0)) by (intros i Hi'; apply (HA i Hi')).
  assert (Ec : cnt = 0 \/ cnt = 1 \/ cnt = 2 \/ cnt = 3) by lia.
  apply (MaxOf_uniq init A (fun i => 0 <= i < pos + cnt)); [apply Hi | exact Hrng | | apply rmax_bits_MaxOf; lia].
  assert (E0 : MaxOf init A (fun i => ((0 <= i < pos /\ i mod 4 = 0) \/ (0 <= i < pos /\ i mod 4 = 2)) \/ ((0 <= i < pos /\ i mod 4 = 1) \/ (0 <= i < pos /\ i mod 4 = 3)))
                 (kmax (kmax (Znth 0 V 0) (Znth 2 V 0)) (kmax (Znth 1 V 0) (Znth 3 V 0)))).
  { apply MaxOf_comb.
    - apply MaxOf_comb; apply M; lia.
    - apply MaxOf_comb; apply M; lia. }
  assert (E2 : MaxOf init A (fun i => (((0 <= i < pos /\ i mod 4 = 0) \/ (0 <= i < pos /\ i mod 4 = 2)) \/ i = pos) \/ (((0 <= i < pos /\ i mod 4 = 1) \/ (0 <= i < pos /\ i mod 4 = 3)) \/ i = pos + 1))
                 (kmax (kmax (kmax (Znth 0 V 0) (Znth 2 V 0)) (Znth pos A 0)) (kmax (kmax (Znth 1 V 0) (Znth 3 V 0)) (Znth (pos + 1) A 0)))).
  { apply MaxOf_comb.
    - apply MaxOf_step. apply MaxOf_comb; apply M; lia.
    - apply MaxOf_step. apply MaxOf_comb; apply M; lia. }
  destruct Ec as [E|[E|[E|E]]]; subst cnt.
  - rewrite (tail0 _ _ _ _ A pos O0 O1 O2 O3).
    eapply MaxOf_ext; [|exact E0]. setiff.
  - rewrite (tail1 _ _ _ _ A pos O0 O1 O2 O3 (HA pos ltac:(lia))).
    eapply MaxOf_ext; [|apply MaxOf_step with (p := pos); exact E0]. setiff.
  - rewrite (tail2 _ _ _ _ A pos O0 O1 O2 O3 (HA pos ltac:(lia)) (HA (pos + 1) ltac:(lia))).
    eapply MaxOf_ext; [|exact E2]. setiff.
  - rewrite (tail3 _ _ _ _ A pos O0 O1 O2 O3 (HA pos ltac:(lia)) (HA (pos + 1) ltac:(lia)) (HA (pos + 2) ltac:(lia))).
    eapply MaxOf_ext; [|apply MaxOf_step with (p := pos + 2); exact E2]. setiff.
Qed.
