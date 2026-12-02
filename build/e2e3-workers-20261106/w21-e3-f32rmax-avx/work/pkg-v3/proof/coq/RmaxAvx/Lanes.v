(* Lane algebra for the AVX f32 rmax u32-acc4 kernel: strided-class maxima in value order (MaxOfV, MAXPS = vmax on
   non-NaN data), loop step, accumulator merge, tail and horizontal reduction.  All lemmas assume NaN-free data
   (condition C-017). *)
From Coq Require Import ZArith List Lia Bool.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From RmaxF32 Require Import LaneBase Core.
From X86Lanes Require Import AvxLists.
From RmaxX86 Require Import MaxV EqLink.
Import ListNotations.
Open Scope Z_scope.
Open Scope list_scope.

Definition ok (z : Z) : Prop := inrange z /\ isnanb z = false.

Definition lane_inv8 (init : Z) (A : list Z) (pos m off : Z) (V : list Z) : Prop :=
  Zlength V = 8 /\ 0 <= pos /\ pos mod m = 0 /\
  forall j, 0 <= j < 8 -> MaxOfV init A (fun i => 0 <= i < pos /\ i mod m = off + j) (Znth j V 0).

Lemma good_N : forall init A N (S : Z -> Prop), ok init -> (forall i, 0 <= i < N -> ok (Znth i A 0)) ->
  (forall i, S i -> 0 <= i < N) -> Good init A S.
Proof.
  intros init A N S [Hi Ni] HA HS. split; [exact Hi|]. split; [exact Ni|].
  intros i Hs. apply HA. apply HS. exact Hs.
Qed.

Lemma vgen_ext : forall {A : Type} n (f g : Z -> A), (forall j, 0 <= j < n -> f j = g j) -> vgen n f = vgen n g.
Proof.
  intros A n f g H. unfold vgen. apply map_ext_in. intros a Ha.
  apply in_map_iff in Ha as [k [Hk Hin]]. apply in_seq in Hin. subst a. apply H. lia.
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

Lemma lane_init_gen : forall init A m off V,
  0 < m -> Zlength V = 8 -> (forall j, 0 <= j < 8 -> Znth j V 0 = init) -> lane_inv8 init A 0 m off V.
Proof.
  intros init A m off V Hm HL H. unfold lane_inv8. split; [exact HL|]. split; [lia|]. split; [apply Zmod_0_l|].
  intros j Hj. rewrite H by exact Hj. apply MaxOfV_empty. intros i. lia.
Qed.

Lemma lane_ok : forall init A pos m off V j,
  lane_inv8 init A pos m off V -> ok init -> (forall i, 0 <= i < pos -> ok (Znth i A 0)) -> 0 <= j < 8 ->
  ok (Znth j V 0).
Proof.
  intros init A pos m off V j [HL [Hp [Hm HJ]]] Hi HA Hj.
  pose proof (HJ j Hj) as M.
  assert (G : Good init A (fun i => 0 <= i < pos /\ i mod m = off + j)) by (eapply good_N; [exact Hi | exact HA | intros i Hs; lia]).
  exact (MaxOfV_good _ _ _ _ G M).
Qed.

Lemma ok_maxps : forall a b, ok a -> ok b -> x86_maxps a b = vmax a b /\ ok (x86_maxps a b).
Proof.
  intros a b [Ha Na] [Hb Nb]. rewrite (x86_maxps_vmax a b Ha Hb Na Nb). split; [reflexivity|].
  destruct (vmax_cases a b) as [E|E]; rewrite E; split; assumption.
Qed.

Lemma lane_step_gen : forall m init A pos off V, 0 < m -> 0 <= off -> off + 8 <= m ->
  (forall i, 0 <= i < pos + m -> ok (Znth i A 0)) -> ok init ->
  lane_inv8 init A pos m off V ->
  lane_inv8 init A (pos + m) m off (vgen 8 (fun j => x86_maxps (Znth j V 0) (Znth (pos + off + j) A 0))).
Proof.
  intros m init A pos off V Hm Ho Hom HA Hi HV.
  pose proof HV as [HL [Hp [Hpm HJ]]].
  unfold lane_inv8. split; [apply Zlength_vgen; lia|]. split; [lia|]. split; [rewrite mod_shift by lia; exact Hpm|].
  intros j Hj. rewrite Znth_vgen by lia.
  eapply MaxOfV_ext; [|apply MaxOfV_step with (p := pos + off + j); [|apply HJ; lia]].
  - intros i. simpl. rewrite (set_step m pos (off + j) i) by lia.
    assert (E : pos + off + j = pos + (off + j)) by lia. rewrite E. tauto.
  - eapply good_N; [exact Hi | exact HA |]. intros i [[H1 H2] | H]; lia.
Qed.

(* the form used by the kernel: x86 max of the accumulator with a 256-bit load at element offset pos + off *)
Lemma lane_step : forall m init (X : list fp32) pos off V, 0 < m -> 0 <= off -> off + 8 <= m ->
  pos + m <= Zlength X ->
  (forall i, 0 <= i < pos + m -> ok (Znth i (bitsl X) 0)) -> ok init ->
  lane_inv8 init (bitsl X) pos m off V ->
  lane_inv8 init (bitsl X) (pos + m) m off (avx_max256_list V (avx_loadu_ps_list X (pos + off))).
Proof.
  intros m init X pos off V Hm Ho Hom HX HA Hi HV.
  pose proof HV as [_ [Hp _]].
  assert (E : avx_max256_list V (avx_loadu_ps_list X (pos + off)) =
              vgen 8 (fun j => x86_maxps (Znth j V 0) (Znth (pos + off + j) (bitsl X) 0))).
  { unfold avx_max256_list, amap2. apply vgen_ext. intros j Hj.
    rewrite Znth_avx_loadu_ps_list by exact Hj. rewrite Znth_bitsl by lia. reflexivity. }
  rewrite E. apply lane_step_gen; assumption.
Qed.

Lemma Znth_max256 : forall X Y j, 0 <= j < 8 -> Znth j (avx_max256_list X Y) 0 = x86_maxps (Znth j X 0) (Znth j Y 0).
Proof. intros. apply Znth_avx_max256_list. exact H. Qed.

Lemma mod8_32 : forall r j, 0 <= r < 32 -> 0 <= j < 8 ->
  (r mod 8 = j <-> (r = j \/ r = 8 + j \/ r = 16 + j \/ r = 24 + j)).
Proof.
  intros r j Hr Hj. pose proof (Z.div_mod r 8 ltac:(lia)) as D. pose proof (Z.mod_pos_bound r 8 ltac:(lia)) as B.
  assert (Q : r / 8 = 0 \/ r / 8 = 1 \/ r / 8 = 2 \/ r / 8 = 3) by lia.
  destruct Q as [Q|[Q|[Q|Q]]]; rewrite Q in D; lia.
Qed.

Lemma mod_32_8 : forall i, i mod 8 = (i mod 32) mod 8.
Proof.
  intros i. replace i with (i mod 32 + (4 * (i / 32)) * 8) at 1 by (pose proof (Z.div_mod i 32 ltac:(lia)); lia).
  rewrite Z.mod_add by lia. reflexivity.
Qed.

(* the four accumulators (classes mod 32 at offsets 0/8/16/24) merged: classes mod 8 *)
Lemma lane_merge : forall init A pos V0 V1 V2 V3,
  lane_inv8 init A pos 32 0 V0 -> lane_inv8 init A pos 32 8 V1 ->
  lane_inv8 init A pos 32 16 V2 -> lane_inv8 init A pos 32 24 V3 ->
  ok init -> (forall i, 0 <= i < pos -> ok (Znth i A 0)) ->
  lane_inv8 init A pos 8 0
    (avx_max256_list (avx_max256_list V0 V1) (avx_max256_list V2 V3)).
Proof.
  intros init A pos V0 V1 V2 V3 H0 H1 H2 H3 Hi HA.
  pose proof H0 as [HL0 [Hp0 [Hm0 J0]]]. pose proof H1 as [HL1 [_ [_ J1]]].
  pose proof H2 as [HL2 [_ [_ J2]]]. pose proof H3 as [HL3 [_ [_ J3]]].
  unfold lane_inv8. split; [apply Zlength_avx_max256_list|]. split; [lia|]. split.
  { replace pos with (0 + (4 * (pos / 32)) * 8) by (pose proof (Z.div_mod pos 32 ltac:(lia)); lia).
    rewrite Z.mod_add by lia. reflexivity. }
  intros j Hj.
  assert (O0 := lane_ok _ _ _ _ _ _ j H0 Hi HA Hj). assert (O1 := lane_ok _ _ _ _ _ _ j H1 Hi HA Hj).
  assert (O2 := lane_ok _ _ _ _ _ _ j H2 Hi HA Hj). assert (O3 := lane_ok _ _ _ _ _ _ j H3 Hi HA Hj).
  rewrite !Znth_max256 by lia.
  assert (GN : forall (S : Z -> Prop), (forall i, S i -> 0 <= i < pos) -> Good init A S)
    by (intros S HS; eapply good_N; [exact Hi | exact HA | exact HS]).
  assert (GU : forall (S : Z -> Prop), (forall i, S i -> 0 <= i < pos) -> Good init A S)
    by (intros S HS; eapply good_N; [exact Hi | exact HA | exact HS]).
  assert (MM : MaxOfV init A
    (fun i => ((0 <= i < pos /\ i mod 32 = 0 + j) \/ (0 <= i < pos /\ i mod 32 = 8 + j)) \/
              ((0 <= i < pos /\ i mod 32 = 16 + j) \/ (0 <= i < pos /\ i mod 32 = 24 + j)))
    (x86_maxps (x86_maxps (Znth j V0 0) (Znth j V1 0)) (x86_maxps (Znth j V2 0) (Znth j V3 0)))).
  { apply MaxOfV_comb.
    - apply GU. intros i Hs. cbv beta in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
    - apply MaxOfV_comb.
      + apply GU. intros i Hs. cbv beta in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
      + apply (J0 j); lia.
      + apply (J1 j); lia.
    - apply MaxOfV_comb.
      + apply GU. intros i Hs. cbv beta in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
      + apply (J2 j); lia.
      + apply (J3 j); lia. }
  eapply MaxOfV_ext; [|exact MM].
  intros i. cbv beta.
  pose proof (Z.mod_pos_bound i 32 ltac:(lia)) as B.
  pose proof (mod8_32 (i mod 32) j B Hj) as M. rewrite <- mod_32_8 in M.
  destruct M as [M1 M2]. split.
  - intros [[[Ha Hb]|[Ha Hb]]|[[Ha Hb]|[Ha Hb]]]; (split; [lia|]); apply M2; [left | right; left | right; right; left | right; right; right]; lia.
  - intros [Ha Hb]. specialize (M1 Hb). destruct M1 as [M1|[M1|[M1|M1]]]; [left; left | left; right | right; left | right; right]; (split; [lia | lia]).
Qed.

(* ------------------------------------------------------------------ tail loop and horizontal reduction *)
Definition TS (pos j k : Z) : Z -> Prop := fun i => (0 <= i < pos /\ i mod 8 = j) \/ (pos <= i < pos + k).

Lemma tail_vec_inv : forall init (X : list fp32) pos cnt V k,
  lane_inv8 init (bitsl X) pos 8 0 V -> ok init -> 0 <= k <= cnt -> pos + cnt <= Zlength X ->
  (forall i, 0 <= i < pos + cnt -> ok (Znth i (bitsl X) 0)) ->
  Zlength (avx_tail_vec V X pos k) = 8 /\
  forall j, 0 <= j < 8 -> MaxOfV init (bitsl X) (TS pos j k) (Znth j (avx_tail_vec V X pos k) 0).
Proof.
  intros init X pos cnt V k HV Hi Hk Hl HA.
  pose proof HV as [HL [Hp [Hm HJ]]].
  destruct Hk as [Hk0 Hkc].
  refine (natlike_ind (fun k => k <= cnt -> Zlength (avx_tail_vec V X pos k) = 8 /\
    forall j, 0 <= j < 8 -> MaxOfV init (bitsl X) (TS pos j k) (Znth j (avx_tail_vec V X pos k) 0)) _ _ k Hk0 Hkc).
  - intros _. rewrite avx_tail_vec_0. split; [exact HL|]. intros j Hj.
    eapply MaxOfV_ext; [|apply HJ; exact Hj]. intros i. unfold TS. rewrite Z.add_0_l. lia.
  - intros k1 Hk IH Hk1. replace (Z.succ k1) with (k1 + 1) in * by lia. destruct (IH ltac:(lia)) as [IL IJ].
    rewrite avx_tail_vec_S by lia.
    split; [apply Zlength_avx_max256_list|].
    intros j Hj. rewrite Znth_max256 by lia. rewrite Znth_avx_set1_list by lia.
    assert (E : bits32 (Znth (pos + k1) X fz) = Znth (pos + k1) (bitsl X) 0) by (rewrite Znth_bitsl by lia; reflexivity).
    rewrite E.
    eapply MaxOfV_ext; [|apply MaxOfV_step with (p := pos + k1); [|apply IJ; exact Hj]].
    + intros i. unfold TS. lia.
    + eapply good_N; [exact Hi | exact HA |]. intros i Hs. unfold TS in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
Qed.

Lemma reduce_expand : forall W, Zlength W = 8 ->
  avx_reduce_list W =
    x86_maxps (x86_maxps (x86_maxps (Znth 0 W 0) (Znth 4 W 0)) (x86_maxps (Znth 2 W 0) (Znth 6 W 0)))
              (x86_maxps (x86_maxps (Znth 1 W 0) (Znth 5 W 0)) (x86_maxps (Znth 3 W 0) (Znth 7 W 0))).
Proof.
  intros W HW.
  unfold avx_reduce_list, avx_cvtss_bits, avx_max_ss_list, avx_movehdup_list, avx_max128_list, avx_movehl_list,
         avx_cast256_128_list, avx_extractf128_hi_list, amap2.
  repeat (rewrite Znth_vgen by lia; cbv beta); simpl; reflexivity.
Qed.

Lemma tail_final : forall init (X : list fp32) pos cnt V,
  lane_inv8 init (bitsl X) pos 8 0 V -> ok init -> 0 <= cnt -> pos + cnt <= Zlength X ->
  (forall i, 0 <= i < pos + cnt -> ok (Znth i (bitsl X) 0)) ->
  fp32_eq (of32 (avx_reduce_list (avx_tail_vec V X pos cnt))) (of32 (rmax_bits init (pos + cnt) (bitsl X))).
Proof.
  intros init X pos cnt V HV Hi Hc Hl HA.
  pose proof HV as [HL [Hp [Hm HJ]]].
  destruct (tail_vec_inv init X pos cnt V cnt HV Hi ltac:(lia) Hl HA) as [WL WJ].
  set (W := avx_tail_vec V X pos cnt) in *.
  rewrite (reduce_expand W WL).
  assert (GN : forall (S : Z -> Prop), (forall i, S i -> 0 <= i < pos + cnt) -> Good init (bitsl X) S)
    by (intros S HS; eapply good_N; [exact Hi | exact HA | exact HS]).
  assert (MV0 : MaxOfV init (bitsl X)
    (fun i => ((TS pos 0 cnt i \/ TS pos 4 cnt i) \/ (TS pos 2 cnt i \/ TS pos 6 cnt i)) \/
              ((TS pos 1 cnt i \/ TS pos 5 cnt i) \/ (TS pos 3 cnt i \/ TS pos 7 cnt i)))
    (x86_maxps (x86_maxps (x86_maxps (Znth 0 W 0) (Znth 4 W 0)) (x86_maxps (Znth 2 W 0) (Znth 6 W 0)))
               (x86_maxps (x86_maxps (Znth 1 W 0) (Znth 5 W 0)) (x86_maxps (Znth 3 W 0) (Znth 7 W 0))))).
  { apply MaxOfV_comb.
    - apply GN. intros i Hs. cbv beta in Hs. unfold TS in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
    - apply MaxOfV_comb.
      + apply GN. intros i Hs. cbv beta in Hs. unfold TS in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
      + apply MaxOfV_comb; [apply GN; intros i Hs; cbv beta in Hs; unfold TS in Hs; repeat match goal with H : _ \/ _ |- _ => destruct H end; lia | apply WJ; lia | apply WJ; lia].
      + apply MaxOfV_comb; [apply GN; intros i Hs; cbv beta in Hs; unfold TS in Hs; repeat match goal with H : _ \/ _ |- _ => destruct H end; lia | apply WJ; lia | apply WJ; lia].
    - apply MaxOfV_comb.
      + apply GN. intros i Hs. cbv beta in Hs. unfold TS in Hs. repeat match goal with H : _ \/ _ |- _ => destruct H end; lia.
      + apply MaxOfV_comb; [apply GN; intros i Hs; cbv beta in Hs; unfold TS in Hs; repeat match goal with H : _ \/ _ |- _ => destruct H end; lia | apply WJ; lia | apply WJ; lia].
      + apply MaxOfV_comb; [apply GN; intros i Hs; cbv beta in Hs; unfold TS in Hs; repeat match goal with H : _ \/ _ |- _ => destruct H end; lia | apply WJ; lia | apply WJ; lia]. }
  assert (MV : MaxOfV init (bitsl X) (fun i => 0 <= i < pos + cnt)
    (x86_maxps (x86_maxps (x86_maxps (Znth 0 W 0) (Znth 4 W 0)) (x86_maxps (Znth 2 W 0) (Znth 6 W 0)))
               (x86_maxps (x86_maxps (Znth 1 W 0) (Znth 5 W 0)) (x86_maxps (Znth 3 W 0) (Znth 7 W 0))))).
  { eapply MaxOfV_ext; [|exact MV0].
    intros i. cbv beta. unfold TS. split.
    - intros H. repeat match goal with H0 : _ \/ _ |- _ => destruct H0 end; lia.
    - intros [H1 H2]. destruct (Z_lt_ge_dec i pos) as [Hlt|Hge].
      + pose proof (Z.mod_pos_bound i 8 ltac:(lia)) as Bd.
        assert (Hcc : i mod 8 = 0 \/ i mod 8 = 1 \/ i mod 8 = 2 \/ i mod 8 = 3 \/ i mod 8 = 4 \/ i mod 8 = 5 \/ i mod 8 = 6 \/ i mod 8 = 7) by lia.
        destruct Hcc as [E|[E|[E|[E|[E|[E|[E|E]]]]]]];
          first [ left; left; left; left; lia | right; left; left; left; lia | left; right; left; left; lia
                | right; right; left; left; lia | left; left; right; left; lia | right; left; right; left; lia
                | left; right; right; left; lia | right; right; right; left; lia ].
      + left; left; left; right; lia. }
  destruct MV as [MV1 [MV2 MV3]].
  pose proof (MaxOfV_good init (bitsl X) _ _ (GN _ (fun i Hs => Hs)) (conj MV1 (conj MV2 MV3))) as [Rr Nr].
  destruct (rmax_bits_MaxOf init (pos + cnt) (bitsl X)) as [K1 [K2 K3]]; [rewrite Zlength_bitsl; lia|].
  assert (Hk : ok (rmax_bits init (pos + cnt) (bitsl X))).
  { destruct K3 as [E | [i [Hs E]]]; rewrite E; [exact Hi | apply HA; lia]. }
  apply fp32_eq_of_vkey; [exact Rr | apply Hk | exact Nr | apply Hk |].
  symmetry. eapply MaxOf_MaxOfV_vkey; [split; [exact K1 | split; [exact K2 | exact K3]] |].
  split; [exact MV1 | split; [exact MV2 | exact MV3]].
Qed.

Lemma ok_bitsl : forall (X : list fp32) n m, Zlength X = n -> m <= n -> no_nan_list X n ->
  forall i, 0 <= i < m -> ok (Znth i (bitsl X) 0).
Proof.
  intros X n m HL Hm H i Hi. split; [apply bitsl_range; lia | apply (no_nan_list_nnl X n); [lia | exact H | lia]].
Qed.

Lemma ok_init : forall (Init : fp32), no_nan Init -> ok (bits32 Init).
Proof.
  intros Init H. split; [|exact H]. pose proof (bits32_range Init) as R. unfold inrange. exact R.
Qed.
