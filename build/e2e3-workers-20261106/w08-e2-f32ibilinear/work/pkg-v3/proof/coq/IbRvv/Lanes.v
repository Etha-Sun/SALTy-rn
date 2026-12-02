(* Lemmas about the IbSpec functional model used by the RVV witnesses (no axioms, only Coq/QCP library facts). *)
From Coq Require Import ZArith List Lia.
From Flocq Require Import IEEE754.Bits.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From IbSpec Require Import IbSpec.
From IbRvvLib Require Import RvvLanes.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp32_of_bits_of_fp32 : forall v, fp32_of_bits (bits_of_fp32 v) = v.
Proof.
  intros v. unfold fp32_of_bits, bits_of_fp32, b32_of_bits, bits_of_b32.
  exact (@binary_float_of_bits_of_binary_float 23 8 eq_refl eq_refl eq_refl v).
Qed.

Lemma f32_lane_roundtrip : forall x, f32_of_lane (lane_of_f32 x) = x.
Proof. intros; unfold f32_of_lane, lane_of_f32; apply fp32_of_bits_of_fp32. Qed.

(* ---- lanes ---- *)
Lemma lanes_n_length : forall {A} (f : Z -> A) (cnt : nat) i, Zlength (lanes_n f i cnt) = Z.of_nat cnt.
Proof.
  intros A f cnt; induction cnt; intros i; simpl.
  - reflexivity.
  - rewrite Zlength_cons, IHcnt. lia.
Qed.

Lemma lanes_length : forall {A} (f : Z -> A) vl, 0 <= vl -> Zlength (lanes vl f) = vl.
Proof. intros; unfold lanes; rewrite lanes_n_length; lia. Qed.

Lemma Znth_lanes_n : forall {A} (f : Z -> A) (cnt : nat) i k d,
  0 <= k < Z.of_nat cnt -> Znth k (lanes_n f i cnt) d = f (i + k).
Proof.
  intros A f cnt; induction cnt; intros i k d H; simpl.
  - lia.
  - destruct (Z.eq_dec k 0).
    + subst. unfold Znth. simpl. f_equal. lia.
    + unfold Znth in *. replace (Z.to_nat k) with (S (Z.to_nat (k - 1))) by lia. simpl.
      rewrite IHcnt by lia. f_equal. lia.
Qed.

Lemma Znth_lanes : forall {A} (f : Z -> A) vl k d, 0 <= k < vl -> Znth k (lanes vl f) d = f k.
Proof.
  intros; unfold lanes. rewrite Znth_lanes_n by lia. f_equal; try lia.
Qed.

Lemma lanes_n_ext : forall {A} (f g : Z -> A) (cnt : nat) i,
  (forall k, 0 <= k < Z.of_nat cnt -> f (i + k) = g (i + k)) -> lanes_n f i cnt = lanes_n g i cnt.
Proof.
  intros A f g cnt; induction cnt; intros i H; simpl.
  - reflexivity.
  - f_equal.
    + specialize (H 0). replace (i + 0) with i in H by lia. apply H. lia.
    + apply IHcnt. intros k Hk. specialize (H (k + 1)). replace (i + (k + 1)) with (i + 1 + k) in H by lia.
      apply H. lia.
Qed.

Lemma lanes_ext : forall {A} (f g : Z -> A) vl, (forall i, 0 <= i < vl -> f i = g i) -> lanes vl f = lanes vl g.
Proof.
  intros A f g vl H. unfold lanes. apply lanes_n_ext. intros k Hk. simpl. apply H. lia.
Qed.

Lemma lanes_n_app : forall {A} (f : Z -> A) (a b : nat) i,
  lanes_n f i (a + b) = lanes_n f i a ++ lanes_n f (i + Z.of_nat a) b.
Proof.
  intros A f a; induction a; intros b i; simpl.
  - f_equal. lia.
  - f_equal. rewrite IHa. f_equal. f_equal. lia.
Qed.

Lemma lanes_n_shift : forall {A} (f : Z -> A) (c : Z) (n : nat) i,
  lanes_n (fun j => f (c + j)) i n = lanes_n f (c + i) n.
Proof.
  intros A f c n; induction n; intros i; simpl.
  - reflexivity.
  - f_equal. rewrite IHn. f_equal. lia.
Qed.

Lemma lanes_app : forall {A} (f : Z -> A) a b, 0 <= a -> 0 <= b ->
  lanes (a + b) f = lanes a f ++ lanes b (fun j => f (a + j)).
Proof.
  intros. unfold lanes. replace (Z.to_nat (a + b)) with (Z.to_nat a + Z.to_nat b)%nat by lia.
  rewrite lanes_n_app, lanes_n_shift. rewrite Z2Nat.id by lia.
  replace (a + 0) with a by lia. reflexivity.
Qed.

Lemma lanes_0 : forall {A} (f : Z -> A), lanes 0 f = [].
Proof. intros; reflexivity. Qed.

(* ---- named lane functions of the intrinsic contracts ---- *)
Lemma Zlength_vle : forall vl k F, 0 <= vl -> Zlength (vle_lanes vl k F) = vl.
Proof. intros; unfold vle_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_vsub : forall vl A B, 0 <= vl -> Zlength (vsub_lanes vl A B) = vl.
Proof. intros; unfold vsub_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_vadd : forall vl A B, 0 <= vl -> Zlength (vadd_lanes vl A B) = vl.
Proof. intros; unfold vadd_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_vmulf : forall vl A s, 0 <= vl -> Zlength (vmulf_lanes vl A s) = vl.
Proof. intros; unfold vmulf_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_vse : forall vl A, 0 <= vl -> Zlength (vse_vals vl A) = vl.
Proof. intros; unfold vse_vals; apply lanes_length; lia. Qed.

Create HintDb vlen.
#[export] Hint Rewrite Zlength_vle Zlength_vsub Zlength_vadd Zlength_vmulf Zlength_vse : vlen.

Lemma vsub_app : forall vl A B T1 T2, Zlength A = vl -> Zlength B = vl ->
  vsub_lanes vl (A ++ T1) (B ++ T2) = vsub_lanes vl A B.
Proof. intros; unfold vsub_lanes; apply lanes_ext; intros; rewrite !app_Znth1 by lia; reflexivity. Qed.
Lemma vadd_app : forall vl A B T1 T2, Zlength A = vl -> Zlength B = vl ->
  vadd_lanes vl (A ++ T1) (B ++ T2) = vadd_lanes vl A B.
Proof. intros; unfold vadd_lanes; apply lanes_ext; intros; rewrite !app_Znth1 by lia; reflexivity. Qed.
Lemma vmulf_app : forall vl A T s, Zlength A = vl -> vmulf_lanes vl (A ++ T) s = vmulf_lanes vl A s.
Proof. intros; unfold vmulf_lanes; apply lanes_ext; intros; rewrite !app_Znth1 by lia; reflexivity. Qed.
Lemma vse_app : forall vl A T, Zlength A = vl -> vse_vals vl (A ++ T) = vse_vals vl A.
Proof. intros; unfold vse_vals; apply lanes_ext; intros; rewrite !app_Znth1 by lia; reflexivity. Qed.

Lemma Znth_vle : forall vl k F i, 0 <= i < vl -> Znth i (vle_lanes vl k F) 0 = lane_of_f32 (Znth (k + i) F fz).
Proof. intros; unfold vle_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_vsub : forall vl A B i, 0 <= i < vl -> Znth i (vsub_lanes vl A B) 0 =
  lane_of_f32 (fp32_sub (f32_of_lane (Znth i A 0)) (f32_of_lane (Znth i B 0))).
Proof. intros; unfold vsub_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_vadd : forall vl A B i, 0 <= i < vl -> Znth i (vadd_lanes vl A B) 0 =
  lane_of_f32 (fp32_add (f32_of_lane (Znth i A 0)) (f32_of_lane (Znth i B 0))).
Proof. intros; unfold vadd_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_vmulf : forall vl A s i, 0 <= i < vl -> Znth i (vmulf_lanes vl A s) 0 =
  lane_of_f32 (fp32_mul (f32_of_lane (Znth i A 0)) s).
Proof. intros; unfold vmulf_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.

(* the full vector expression of the kernel body equals the reference element lanes *)
Lemma vec_ib : forall vl r0 r1 r2 r3 F ah av, 0 <= vl ->
  let L0 := vle_lanes vl r0 F in let L1 := vle_lanes vl r1 F in
  let L2 := vle_lanes vl r2 F in let L3 := vle_lanes vl r3 F in
  let VT := vadd_lanes vl L0 (vmulf_lanes vl (vsub_lanes vl L1 L0) ah) in
  let VB := vadd_lanes vl L2 (vmulf_lanes vl (vsub_lanes vl L3 L2) ah) in
  vse_vals vl (vadd_lanes vl VT (vmulf_lanes vl (vsub_lanes vl VB VT) av)) =
  lanes vl (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros vl r0 r1 r2 r3 F ah av Hvl L0 L1 L2 L3 VT VB.
  unfold vse_vals. apply lanes_ext. intros i Hi.
  subst VT VB L0 L1 L2 L3.
  repeat first [ rewrite Znth_vadd by lia | rewrite Znth_vmulf by lia | rewrite Znth_vsub by lia
               | rewrite Znth_vle by lia | rewrite f32_lane_roundtrip ].
  unfold ib_elem. reflexivity.
Qed.

(* ---- ib_write / ib_pix / ib_state ---- *)
Lemma Zlength_ib_write : forall L s X, 0 <= s -> s + Zlength X <= Zlength L ->
  Zlength (ib_write L s X) = Zlength L.
Proof.
  intros. pose proof (Zlength_nonneg X). unfold ib_write. rewrite !Zlength_app.
  rewrite Zlength_sublist by lia. rewrite Zlength_sublist by lia. lia.
Qed.

Lemma Znth_ib_write : forall L s X i, 0 <= s -> s + Zlength X <= Zlength L -> 0 <= i < Zlength L ->
  Znth i (ib_write L s X) fz =
    if Z_lt_dec i s then Znth i L fz
    else if Z_lt_dec i (s + Zlength X) then Znth (i - s) X fz else Znth i L fz.
Proof.
  intros L s X i Hs Hb Hi. pose proof (Zlength_nonneg X).
  unfold ib_write.
  assert (E1 : Zlength (sublist 0 s L) = s) by (rewrite Zlength_sublist by lia; lia).
  destruct (Z_lt_dec i s).
  - rewrite app_Znth1 by lia. rewrite Znth_sublist0 by lia. reflexivity.
  - rewrite app_Znth2 by lia. rewrite E1.
    destruct (Z_lt_dec i (s + Zlength X)).
    + rewrite app_Znth1 by lia. reflexivity.
    + rewrite app_Znth2 by lia. rewrite Znth_sublist by lia. f_equal. lia.
Qed.

Lemma ib_write_write : forall L s A X, 0 <= s -> 0 <= Zlength A -> 0 <= Zlength X ->
  s + Zlength A + Zlength X <= Zlength L ->
  ib_write (ib_write L s A) (s + Zlength A) X = ib_write L s (A ++ X).
Proof.
  intros L s A X Hs HA HX Hb.
  assert (HL : Zlength (ib_write L s A) = Zlength L) by (apply Zlength_ib_write; lia).
  assert (HR : Zlength (ib_write L s (A ++ X)) = Zlength L) by (apply Zlength_ib_write; rewrite ?Zlength_app; lia).
  assert (HO : Zlength (ib_write (ib_write L s A) (s + Zlength A) X) = Zlength L).
  { rewrite (Zlength_ib_write (ib_write L s A) (s + Zlength A) X) by (rewrite ?HL; lia). exact HL. }
  apply (proj2 (list_eq_ext _ _ fz)). split.
  - rewrite HO, HR. reflexivity.
  - intros i Hi. rewrite HO in Hi.
    rewrite (Znth_ib_write (ib_write L s A) (s + Zlength A) X i) by (rewrite ?HL; lia).
    rewrite (Znth_ib_write L s (A ++ X) i) by (rewrite ?Zlength_app; lia).
    rewrite (Znth_ib_write L s A i) by lia.
    rewrite Zlength_app.
    repeat match goal with |- context [Z_lt_dec ?a ?b] => destruct (Z_lt_dec a b) end;
      try (exfalso; lia).
    all: first [ reflexivity | (rewrite app_Znth1 by lia; reflexivity)
               | (rewrite app_Znth2 by lia; f_equal; lia) ].
Qed.

Lemma Zlength_ib_pix : forall T F W off fb k lo cnt, 0 <= cnt -> Zlength (ib_pix T F W off fb k lo cnt) = cnt.
Proof. intros; unfold ib_pix; apply lanes_length; lia. Qed.

Lemma ib_pix_app : forall T F W off fb k lo a b, 0 <= a -> 0 <= b ->
  ib_pix T F W off fb k lo a ++ ib_pix T F W off fb k (lo + a) b = ib_pix T F W off fb k lo (a + b).
Proof.
  intros. unfold ib_pix. rewrite (lanes_app _ a b) by lia. f_equal.
  apply lanes_ext. intros j Hj. f_equal. lia.
Qed.

Lemma ib_write_nil : forall L s, 0 <= s <= Zlength L -> ib_write L s [] = L.
Proof.
  intros. unfold ib_write. rewrite Zlength_nil. simpl. rewrite Z.add_0_r.
  rewrite <- sublist_split by lia. apply sublist_self. reflexivity.
Qed.

Lemma Zlength_ib_run_n : forall T F W off fb n inc4 Out (k : nat),
  0 <= n -> 0 <= inc4 ->
  (forall k', 0 <= k' < Z.of_nat k -> k' * (n + inc4) + n <= Zlength Out) ->
  Zlength (ib_run_n T F W off fb n inc4 Out k) = Zlength Out.
Proof.
  intros T F W off fb n inc4 Out k Hn Hi; induction k as [|k IH]; intros H; simpl.
  - reflexivity.
  - assert (H1 : Zlength (ib_run_n T F W off fb n inc4 Out k) = Zlength Out).
    { apply IH. intros k' Hk. apply H. lia. }
    assert (Hk : Z.of_nat k * (n + inc4) + n <= Zlength Out) by (apply H; lia).
    assert (0 <= Z.of_nat k * (n + inc4)) by (apply Z.mul_nonneg_nonneg; lia).
    rewrite Zlength_ib_write; rewrite ?Zlength_ib_pix; lia.
Qed.

Lemma Zlength_ib_run : forall T F W Out off fb n inc4 k,
  0 <= n -> 0 <= inc4 -> 0 <= k ->
  (forall k', 0 <= k' < k -> k' * (n + inc4) + n <= Zlength Out) ->
  Zlength (ib_run T F W Out off fb n inc4 k) = Zlength Out.
Proof.
  intros. unfold ib_run. apply Zlength_ib_run_n; auto.
  intros k' Hk'. apply H2. rewrite Z2Nat.id in Hk' by lia. lia.
Qed.

Lemma ib_run_succ : forall T F W Out off fb n inc4 k, 0 <= k ->
  ib_run T F W Out off fb n inc4 (k + 1) = ib_state T F W Out off fb n inc4 k n.
Proof.
  intros. unfold ib_run at 1, ib_state. replace (Z.to_nat (k + 1)) with (S (Z.to_nat k)) by lia.
  simpl. rewrite Z2Nat.id by lia. reflexivity.
Qed.

Lemma ib_state_0 : forall T F W Out off fb n inc4 k,
  0 <= k * (n + inc4) <= Zlength (ib_run T F W Out off fb n inc4 k) ->
  ib_state T F W Out off fb n inc4 k 0 = ib_run T F W Out off fb n inc4 k.
Proof.
  intros. unfold ib_state, ib_pix. rewrite lanes_0. apply ib_write_nil. exact H.
Qed.

Lemma ib_state_step : forall T F W Out off fb n inc4 k d vl,
  0 <= k -> 0 <= d -> 0 <= vl -> 0 <= n -> 0 <= inc4 ->
  d + vl <= n -> k * (n + inc4) + n <= Zlength (ib_run T F W Out off fb n inc4 k) ->
  ib_write (ib_state T F W Out off fb n inc4 k d) (k * (n + inc4) + d) (ib_pix T F W off fb k d vl)
  = ib_state T F W Out off fb n inc4 k (d + vl).
Proof.
  intros T F W Out off fb n inc4 k d vl Hk Hd Hvl Hn Hi Hdv Hb.
  unfold ib_state at 1.
  assert (Hp : Zlength (ib_pix T F W off fb k 0 d) = d) by (apply Zlength_ib_pix; lia).
  assert (0 <= k * (n + inc4)) by (apply Z.mul_nonneg_nonneg; lia).
  replace (k * (n + inc4) + d) with (k * (n + inc4) + Zlength (ib_pix T F W off fb k 0 d)) by lia.
  rewrite ib_write_write by (rewrite ?Hp, ?Zlength_ib_pix; lia).
  unfold ib_state. f_equal.
  replace d with (0 + d) at 2 by lia.
  rewrite ib_pix_app by lia. reflexivity.
Qed.

Lemma ib_geom_facts : forall n inc4 P tot, ib_geom n inc4 P tot ->
  0 < n /\ 0 <= inc4 /\ 0 < P /\ (P - 1) * (n + inc4) + n <= tot /\ n <= tot /\ 0 <= (P - 1) * (n + inc4).
Proof.
  intros n inc4 P tot (H1 & H2 & H3 & H4).
  assert (0 <= (P - 1) * (n + inc4)) by (apply Z.mul_nonneg_nonneg; lia).
  repeat split; lia.
Qed.

Lemma ib_run_len : forall T F W Out off fb n inc4 P k,
  ib_geom n inc4 P (Zlength Out) -> 0 <= k -> k < P ->
  k * (n + inc4) + n <= Zlength (ib_run T F W Out off fb n inc4 k).
Proof.
  intros T F W Out off fb n inc4 P k Hg Hk HkP.
  destruct Hg as (H1 & H2 & H3 & H4).
  assert (Hmono : forall k', 0 <= k' <= P - 1 -> k' * (n + inc4) <= (P - 1) * (n + inc4))
    by (intros; apply Z.mul_le_mono_nonneg_r; lia).
  rewrite Zlength_ib_run; try lia.
  - specialize (Hmono k ltac:(lia)). lia.
  - intros k' Hk'. specialize (Hmono k' ltac:(lia)). lia.
Qed.

Lemma ib_state_00 : forall T F W Out off fb n inc4,
  ib_state T F W Out off fb n inc4 0 0 = Out.
Proof.
  intros. rewrite ib_state_0.
  - reflexivity.
  - unfold ib_run. simpl. pose proof (Zlength_nonneg Out). lia.
Qed.

Lemma quot_row : forall a fb d i, 0 <= a - fb -> 0 <= d -> i = a + 4 * d ->
  Z.quot (i - fb) 4 = (a - fb) / 4 + d.
Proof.
  intros a fb d i H1 H2 H3. subst i.
  rewrite Z.quot_div_nonneg by lia.
  replace (a + 4 * d - fb) with ((a - fb) + d * 4) by lia.
  rewrite Z.div_add by lia. reflexivity.
Qed.

Lemma vec_ib2 : forall vl r0 r1 r2 r3 F ah av, 0 <= vl ->
  vse_vals vl (vadd_lanes vl
      (vadd_lanes vl (vle_lanes vl r0 F) (vmulf_lanes vl (vsub_lanes vl (vle_lanes vl r1 F) (vle_lanes vl r0 F)) ah))
      (vmulf_lanes vl (vsub_lanes vl
          (vadd_lanes vl (vle_lanes vl r2 F) (vmulf_lanes vl (vsub_lanes vl (vle_lanes vl r3 F) (vle_lanes vl r2 F)) ah))
          (vadd_lanes vl (vle_lanes vl r0 F) (vmulf_lanes vl (vsub_lanes vl (vle_lanes vl r1 F) (vle_lanes vl r0 F)) ah))) av)) =
  lanes vl (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof. intros. exact (vec_ib vl r0 r1 r2 r3 F ah av H). Qed.

Definition ibvec (vl r0 r1 r2 r3 : Z) (F : list fp32) (ah av : fp32)
  (T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27 : list Z) : list Z :=
  let L0 := vle_lanes vl r0 F ++ T15 in
  let L1 := vle_lanes vl r1 F ++ T16 in
  let L2 := vle_lanes vl r2 F ++ T17 in
  let L3 := vle_lanes vl r3 F ++ T18 in
  let D01 := vsub_lanes vl L1 L0 ++ T19 in
  let D23 := vsub_lanes vl L3 L2 ++ T20 in
  let M01 := vmulf_lanes vl D01 ah ++ T21 in
  let M23 := vmulf_lanes vl D23 ah ++ T22 in
  let VT := vadd_lanes vl L0 M01 ++ T23 in
  let VB := vadd_lanes vl L2 M23 ++ T24 in
  let DV := vsub_lanes vl VB VT ++ T25 in
  let MV := vmulf_lanes vl DV av ++ T26 in
  vadd_lanes vl VT MV ++ T27.

Ltac zlen := try reflexivity; rewrite ?Zlength_vle, ?Zlength_vsub, ?Zlength_vadd, ?Zlength_vmulf by lia; try reflexivity.

Lemma vse_ibvec : forall vl r0 r1 r2 r3 F ah av T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27,
  0 <= vl ->
  vse_vals vl (ibvec vl r0 r1 r2 r3 F ah av T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27) =
  lanes vl (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros. unfold ibvec. cbv zeta.
  repeat first [ rewrite vse_app by zlen | rewrite vadd_app by zlen | rewrite vsub_app by zlen
               | rewrite vmulf_app by zlen ].
  apply vec_ib2. auto.
Qed.

Lemma ib_step_eq : forall T F W Out off fb n inc4 k d vl i0 i1 i2 i3 ah av
    T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27,
  0 <= k -> 0 <= d -> 0 <= vl -> 0 <= n -> 0 <= inc4 -> d + vl <= n ->
  k * (n + inc4) + n <= Zlength (ib_run T F W Out off fb n inc4 k) ->
  Z.quot (i0 - fb) 4 = ib_row T off fb (4 * k) + d ->
  Z.quot (i1 - fb) 4 = ib_row T off fb (4 * k + 1) + d ->
  Z.quot (i2 - fb) 4 = ib_row T off fb (4 * k + 2) + d ->
  Z.quot (i3 - fb) 4 = ib_row T off fb (4 * k + 3) + d ->
  ah = Znth (2 * k) W fz -> av = Znth (2 * k + 1) W fz ->
  ib_write (ib_state T F W Out off fb n inc4 k d) (k * (n + inc4) + d)
    (vse_vals vl (ibvec vl (Z.quot (i0 - fb) 4) (Z.quot (i1 - fb) 4) (Z.quot (i2 - fb) 4) (Z.quot (i3 - fb) 4)
       F ah av T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27))
  = ib_state T F W Out off fb n inc4 k (d + vl).
Proof.
  intros T F W Out off fb n inc4 k d vl i0 i1 i2 i3 ah av T15 T16 T17 T18 T19 T20 T21 T22 T23 T24 T25 T26 T27
    Hk Hd Hvl Hn Hi Hdv Hb H0 H1 H2 H3 Hah Hav.
  rewrite vse_ibvec by lia.
  rewrite <- (ib_state_step T F W Out off fb n inc4 k d vl) by lia.
  f_equal. unfold ib_pix. apply lanes_ext. intros j Hj.
  unfold ib_val. rewrite H0, H1, H2, H3, Hah, Hav.
  rewrite !Z.add_assoc. reflexivity.
Qed.

Lemma sub_step1 : forall {A} (l : list A) c P o,
  0 < c -> 1 <= o -> o <= P -> c * P <= Zlength l ->
  sublist 0 (c * (P - o)) l ++ sublist 0 (c * o - c * (o - 1)) (sublist (c * (P - o)) (c * P) l)
  = sublist 0 (c * (P - (o - 1))) l.
Proof.
  intros A l c P o Hc Ho HoP Hl.
  assert (Hcn : 0 <= c * (P - o)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hcd : c * o - c * (o - 1) = c) by ring.
  assert (Hcm : c * (P - (o - 1)) = c * (P - o) + c) by ring.
  assert (Hcp : c * P = c * (P - o) + c * o) by ring.
  assert (Hco : c <= c * o) by nia.
  rewrite Hcd. rewrite Zsublist_Zsublist by lia.
  rewrite (sublist_split 0 (c * (P - (o - 1))) (c * (P - o)) l) by lia.
  rewrite Hcm. f_equal. f_equal; lia.
Qed.

Lemma sub_step2 : forall {A} (l : list A) c P o,
  0 < c -> 1 <= o -> o <= P ->
  sublist (c * o - c * (o - 1)) (c * o) (sublist (c * (P - o)) (c * P) l)
  = sublist (c * (P - (o - 1))) (c * P) l.
Proof.
  intros A l c P o Hc Ho HoP.
  assert (Hcn : 0 <= c * (P - o)) by (apply Z.mul_nonneg_nonneg; lia).
  assert (Hcd : c * o - c * (o - 1) = c) by ring.
  assert (Hcm : c * (P - (o - 1)) = c * (P - o) + c) by ring.
  assert (Hcp : c * P = c * (P - o) + c * o) by ring.
  assert (Hco : c <= c * o) by nia.
  rewrite Hcd. rewrite Zsublist_Zsublist by lia.
  f_equal; lia.
Qed.

Lemma wrap_add_l : forall x y, unsigned_last_nbits (unsigned_last_nbits x 64 + y) 64 = unsigned_last_nbits (x + y) 64.
Proof.
  intros. unfold unsigned_last_nbits. apply Z.add_mod_idemp_l. lia.
Qed.

Lemma addr_off : forall i X fb k,
  i = X + 4 * k -> 0 <= X - fb -> (X - fb) mod 4 = 0 -> 0 <= k ->
  Z.rem (i - fb) 4 = 0 /\ Z.quot (i - fb) 4 = (X - fb) / 4 + k.
Proof.
  intros i X fb k Hi H0 Hm Hk. subst i.
  replace (X + 4 * k - fb) with ((X - fb) + k * 4) by lia.
  rewrite Z.rem_mod_nonneg by lia. rewrite Z.quot_div_nonneg by lia.
  rewrite Z.mod_add by lia. rewrite Z.div_add by lia. split; lia.
Qed.

Lemma out_wrap : forall o o0 k,
  o = wrap64 (o0 + 4 * k) -> 0 <= o0 -> 0 <= k -> o0 + 4 * k < two64 ->
  o = o0 + k * 4.
Proof.
  intros o o0 k Ho H0 Hk Hb. subst o. unfold wrap64, unsigned_last_nbits.
  unfold two64 in Hb.
  rewrite Z.mod_small by (change (2 ^ 64) with 18446744073709551616; lia).
  lia.
Qed.

Lemma out_off : forall o o0 k,
  o = o0 + k * 4 -> 0 <= k ->
  Z.rem (o - o0) 4 = 0 /\ Z.quot (o - o0) 4 = k.
Proof.
  intros o o0 k Ho Hk. subst o.
  replace (o0 + k * 4 - o0) with (k * 4) by lia.
  rewrite Z.rem_mul by lia. rewrite Z.quot_mul by lia. split; reflexivity.
Qed.
