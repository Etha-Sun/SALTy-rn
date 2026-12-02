(* Lemmas about the IbSpec functional model and the SSE lane library used by the SSE kernel proof (no axioms, only Coq/QCP library facts). *)
From Coq Require Import ZArith List Lia.
From Flocq Require Import IEEE754.Bits.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic.
Import Snaive_C_Rules64.
From IbSpec Require Import IbSpec.
From IbSseLib Require Import SseLanes.
From IbSse Require Import Model.
Import ListNotations.
Local Open Scope Z_scope.

Lemma fp32_of_bits_of_fp32 : forall v, fp32_of_bits (bits_of_fp32 v) = v.
Proof.
  intros v. unfold fp32_of_bits, bits_of_fp32, b32_of_bits, bits_of_b32.
  exact (@binary_float_of_bits_of_binary_float 23 8 eq_refl eq_refl eq_refl v).
Qed.

Lemma sse_f32_lane : forall x, sse_f32 (sse_lane x) = x.
Proof. intros; unfold sse_f32, sse_lane; apply fp32_of_bits_of_fp32. Qed.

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

(* ================= SSE lane library: lengths and lanes ================= *)
Lemma Zlength_sse_loadu : forall F k, Zlength (sse_loadu_lanes F k) = 4.
Proof. intros; unfold sse_loadu_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_sse_add : forall X Y, Zlength (sse_add_lanes X Y) = 4.
Proof. intros; unfold sse_add_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_sse_sub : forall X Y, Zlength (sse_sub_lanes X Y) = 4.
Proof. intros; unfold sse_sub_lanes; apply lanes_length; lia. Qed.
Lemma Zlength_sse_mul : forall X Y, Zlength (sse_mul_lanes X Y) = 4.
Proof. intros; unfold sse_mul_lanes; apply lanes_length; lia. Qed.

Lemma Znth_sse_loadu : forall F k i, 0 <= i < 4 -> Znth i (sse_loadu_lanes F k) 0 = sse_lane (Znth (k + i) F fz).
Proof. intros; unfold sse_loadu_lanes; rewrite Znth_lanes by lia; f_equal; f_equal; lia. Qed.
Lemma Znth_sse_add : forall X Y i, 0 <= i < 4 ->
  Znth i (sse_add_lanes X Y) 0 = sse_lane (fp32_add (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0))).
Proof. intros; unfold sse_add_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_sse_sub : forall X Y i, 0 <= i < 4 ->
  Znth i (sse_sub_lanes X Y) 0 = sse_lane (fp32_sub (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0))).
Proof. intros; unfold sse_sub_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_sse_mul : forall X Y i, 0 <= i < 4 ->
  Znth i (sse_mul_lanes X Y) 0 = sse_lane (fp32_mul (sse_f32 (Znth i X 0)) (sse_f32 (Znth i Y 0))).
Proof. intros; unfold sse_mul_lanes; rewrite Znth_lanes by lia; reflexivity. Qed.
Lemma Znth_sse_splat : forall z i, 0 <= i < 4 -> Znth i (sse_splat z) 0 = z.
Proof.
  intros z i H. unfold sse_splat. assert (i = 0 \/ i = 1 \/ i = 2 \/ i = 3) as [-> | [-> | [-> | ->]]] by lia; reflexivity.
Qed.

(* ---- the vector pipeline of one pixel (4 lanes) ---- *)
Definition sse_ibvec (F : list fp32) (r0 r1 r2 r3 : Z) (ah av : fp32) : list Z :=
  sse_add_lanes
    (sse_add_lanes (sse_loadu_lanes F r0)
       (sse_mul_lanes (sse_sub_lanes (sse_loadu_lanes F r1) (sse_loadu_lanes F r0)) (sse_splat (sse_lane ah))))
    (sse_mul_lanes
       (sse_sub_lanes
          (sse_add_lanes (sse_loadu_lanes F r2)
             (sse_mul_lanes (sse_sub_lanes (sse_loadu_lanes F r3) (sse_loadu_lanes F r2)) (sse_splat (sse_lane ah))))
          (sse_add_lanes (sse_loadu_lanes F r0)
             (sse_mul_lanes (sse_sub_lanes (sse_loadu_lanes F r1) (sse_loadu_lanes F r0)) (sse_splat (sse_lane ah)))))
       (sse_splat (sse_lane av))).

Lemma sse_ibvec_lane : forall F r0 r1 r2 r3 ah av j, 0 <= j < 4 ->
  Znth j (sse_ibvec F r0 r1 r2 r3 ah av) 0 =
  sse_lane (ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros F r0 r1 r2 r3 ah av j Hj. unfold sse_ibvec.
  repeat first [ rewrite Znth_sse_add by lia | rewrite Znth_sse_sub by lia | rewrite Znth_sse_mul by lia
               | rewrite Znth_sse_loadu by lia | rewrite Znth_sse_splat by lia | rewrite sse_f32_lane ].
  unfold ib_elem. reflexivity.
Qed.

Lemma sse_storeu_ibvec : forall F r0 r1 r2 r3 ah av,
  sse_storeu_vals (sse_ibvec F r0 r1 r2 r3 ah av) =
  lanes 4 (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros. unfold sse_storeu_vals. apply lanes_ext. intros j Hj.
  rewrite sse_ibvec_lane by lia. apply sse_f32_lane.
Qed.

Lemma sse_storel_ibvec : forall F r0 r1 r2 r3 ah av,
  sse_storel_vals (sse_ibvec F r0 r1 r2 r3 ah av) =
  lanes 2 (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros. unfold sse_storel_vals. apply lanes_ext. intros j Hj.
  rewrite sse_ibvec_lane by lia. apply sse_f32_lane.
Qed.

Lemma sse_store_ss_ibvec : forall F r0 r1 r2 r3 ah av,
  sse_store_ss_vals (sse_ibvec F r0 r1 r2 r3 ah av) =
  lanes 1 (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av).
Proof.
  intros. unfold sse_store_ss_vals. apply lanes_ext. intros j Hj.
  rewrite sse_ibvec_lane by lia. apply sse_f32_lane.
Qed.

(* the second half of the tail: store_ss of movehl(V, V) writes lane 2 of V *)
Lemma Znth0_cons : forall {A} (a : A) l d, Znth 0 (a :: l) d = a.
Proof. reflexivity. Qed.

Lemma sse_store_ss_movehl_ibvec : forall F r0 r1 r2 r3 ah av,
  sse_store_ss_vals (sse_movehl_lanes (sse_ibvec F r0 r1 r2 r3 ah av) (sse_ibvec F r0 r1 r2 r3 ah av)) =
  lanes 1 (fun j => ib_elem (Znth (r0 + 2 + j) F fz) (Znth (r1 + 2 + j) F fz) (Znth (r2 + 2 + j) F fz) (Znth (r3 + 2 + j) F fz) ah av).
Proof.
  intros. unfold sse_store_ss_vals, sse_movehl_lanes. apply lanes_ext. intros j Hj.
  assert (j = 0) by lia; subst j. rewrite Znth0_cons.
  replace (Znth 2 (sse_ibvec F r0 r1 r2 r3 ah av) 0) with
    (sse_lane (ib_elem (Znth (r0 + 2) F fz) (Znth (r1 + 2) F fz) (Znth (r2 + 2) F fz) (Znth (r3 + 2) F fz) ah av))
    by (rewrite sse_ibvec_lane by lia; reflexivity).
  rewrite sse_f32_lane. rewrite !Z.add_0_r. reflexivity.
Qed.

(* ---- one step of the reference state ---- *)
Lemma sse_step : forall T F W Out off fb n inc4 k d vl p r0 r1 r2 r3 ah av vals,
  0 <= k -> 0 <= d -> 0 <= vl -> 0 <= n -> 0 <= inc4 -> d + vl <= n ->
  k * (n + inc4) + n <= Zlength (ib_run T F W Out off fb n inc4 k) ->
  p = k * (n + inc4) + d ->
  r0 = ib_row T off fb (4 * k) + d -> r1 = ib_row T off fb (4 * k + 1) + d ->
  r2 = ib_row T off fb (4 * k + 2) + d -> r3 = ib_row T off fb (4 * k + 3) + d ->
  ah = Znth (2 * k) W fz -> av = Znth (2 * k + 1) W fz ->
  vals = lanes vl (fun j => ib_elem (Znth (r0 + j) F fz) (Znth (r1 + j) F fz) (Znth (r2 + j) F fz) (Znth (r3 + j) F fz) ah av) ->
  ib_write (ib_state T F W Out off fb n inc4 k d) p vals = ib_state T F W Out off fb n inc4 k (d + vl).
Proof.
  intros T F W Out off fb n inc4 k d vl p r0 r1 r2 r3 ah av vals Hk Hd Hvl Hn Hi Hdv Hb Hp H0 H1 H2 H3 Hah Hav Hv.
  subst p vals.
  rewrite <- (ib_state_step T F W Out off fb n inc4 k d vl) by lia.
  f_equal. unfold ib_pix. apply lanes_ext. intros j Hj.
  unfold ib_val. rewrite H0, H1, H2, H3, Hah, Hav.
  rewrite !Z.add_assoc. reflexivity.
Qed.

(* ---- the loop-entry alpha vectors (loadl, unpacklo, movelh / movehl) ---- *)
Lemma sse_alpha_h : forall U W,
  sse_movelh_lanes (sse_unpacklo_lanes (sse_loadl_lanes U W) (sse_loadl_lanes U W))
                   (sse_unpacklo_lanes (sse_loadl_lanes U W) (sse_loadl_lanes U W)) = sse_splat (sse_lane (Znth 0 W fz)).
Proof. intros. reflexivity. Qed.
Lemma sse_alpha_v : forall U W,
  sse_movehl_lanes (sse_unpacklo_lanes (sse_loadl_lanes U W) (sse_loadl_lanes U W))
                   (sse_unpacklo_lanes (sse_loadl_lanes U W) (sse_loadl_lanes U W)) = sse_splat (sse_lane (Znth 1 W fz)).
Proof. intros. reflexivity. Qed.

(* tail masks: c in {4,8,12} bytes; c&8 selects the 2-float store, c&4 the 1-float store *)
Lemma land_tail : forall c, 0 <= c -> c < 16 -> Z.rem c 4 = 0 ->
  (Z.land c 8 <> 0 -> 8 <= c) /\ (Z.land c 4 <> 0 -> Z.land c 8 <> 0 -> c = 12) /\
  (Z.land c 4 <> 0 -> 4 <= c).
Proof.
  intros c H0 H1 H2.
  assert (Hc : c = 0 \/ c = 4 \/ c = 8 \/ c = 12)
    by (pose proof (Z.quot_rem c 4 ltac:(lia)); pose proof (Z.rem_bound_abs c 4 ltac:(lia)); lia).
  destruct Hc as [-> | [-> | [-> | ->]]]; repeat split; intros;
    first [ lia | (exfalso; repeat match goal with H : Z.land _ _ <> 0 |- _ => first [ (apply H; reflexivity) | clear H ] end) ].
Qed.
