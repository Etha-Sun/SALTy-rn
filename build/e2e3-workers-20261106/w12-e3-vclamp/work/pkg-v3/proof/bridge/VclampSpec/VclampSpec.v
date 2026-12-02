(* Functional models of the original NEON (A) and AVX2 (B) vclamp kernels, as position-dependent lists.
   clampMM x = min(max(x,lo),hi)   (reference order, XNNPACK scalar/RVV)
   clampmM x = max(min(x,hi),lo)   (tail order of the SIMD kernels)
   A (NEON u64): MM for positions < 64*(batch/64), mM from there on.
   B (AVX2 u128): s8: MM for positions < 128*(batch/128), mM from there on;  u8: MM everywhere. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Local Open Scope Z_scope.
Import ListNotations.

Definition clampMM (x lo hi : Z) : Z := Z.min (Z.max x lo) hi.
Definition clampmM (x lo hi : Z) : Z := Z.max (Z.min x hi) lo.

Definition vgen (f : Z -> Z) (n : Z) : list Z := map f (map Z.of_nat (seq 0 (Z.to_nat n))).

Definition a_el (lo hi b : Z) (L : list Z) (i : Z) : Z :=
  if i <? 64 * Z.quot b 64 then clampMM (Znth i L 0) lo hi else clampmM (Znth i L 0) lo hi.
Definition a_out (lo hi b : Z) (L : list Z) (k : Z) : list Z := vgen (a_el lo hi b L) k.

Definition b8s_el (lo hi b : Z) (L : list Z) (i : Z) : Z :=
  if i <? 128 * Z.quot b 128 then clampMM (Znth i L 0) lo hi else clampmM (Znth i L 0) lo hi.
Definition b8s_out (lo hi b : Z) (L : list Z) (k : Z) : list Z := vgen (b8s_el lo hi b L) k.

Definition b8u_el (lo hi b : Z) (L : list Z) (i : Z) : Z := clampMM (Znth i L 0) lo hi.
Definition b8u_out (lo hi b : Z) (L : list Z) (k : Z) : list Z := vgen (b8u_el lo hi b L) k.

(* ---- generated-list algebra ---- *)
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

Lemma Znth_ext : forall l1 l2 : list Z, Zlength l1 = Zlength l2 ->
  (forall i, 0 <= i < Zlength l1 -> Znth i l1 0 = Znth i l2 0) -> l1 = l2.
Proof.
  intros l1 l2 HL H. apply (nth_ext l1 l2 0 0).
  - rewrite !Zlength_correct in HL. lia.
  - intros n Hn. specialize (H (Z.of_nat n)). unfold Znth in H. rewrite Nat2Z.id in H.
    apply H. rewrite Zlength_correct. lia.
Qed.

Lemma Znth_app_l : forall (l1 l2 : list Z) i, 0 <= i < Zlength l1 -> Znth i (l1 ++ l2) 0 = Znth i l1 0.
Proof.
  intros. unfold Znth. apply app_nth1. rewrite Zlength_correct in H. lia.
Qed.

Lemma Znth_app_r : forall (l1 l2 : list Z) i, Zlength l1 <= i -> Znth i (l1 ++ l2) 0 = Znth (i - Zlength l1) l2 0.
Proof.
  intros. unfold Znth. rewrite app_nth2 by (rewrite Zlength_correct in H; lia).
  f_equal. rewrite Zlength_correct. lia.
Qed.

Lemma vgen_ext : forall f g n, (forall i, 0 <= i < n -> f i = g i) -> vgen f n = vgen g n.
Proof.
  intros. destruct (Z_le_dec 0 n) as [Hn|Hn].
  - apply Znth_ext; [rewrite !Zlength_vgen; lia|].
    intros i Hi. rewrite Zlength_vgen in Hi by lia. rewrite !Znth_vgen by lia. apply H. lia.
  - unfold vgen. replace (Z.to_nat n) with O by lia. reflexivity.
Qed.

Lemma vgen_app : forall f n m, 0 <= n -> 0 <= m ->
  vgen f (n + m) = vgen f n ++ vgen (fun i => f (n + i)) m.
Proof.
  intros. apply Znth_ext.
  - rewrite Zlength_app, !Zlength_vgen; lia.
  - intros i Hi. rewrite Zlength_vgen in Hi by lia.
    rewrite Znth_vgen by lia.
    destruct (Z_lt_dec i n).
    + rewrite Znth_app_l by (rewrite Zlength_vgen; lia). rewrite Znth_vgen by lia. reflexivity.
    + rewrite Znth_app_r by (rewrite Zlength_vgen; lia). rewrite Zlength_vgen by lia.
      rewrite Znth_vgen by lia. f_equal. lia.
Qed.

Lemma quot64_bounds : forall b, 0 <= b -> 64 * Z.quot b 64 <= b < 64 * Z.quot b 64 + 64.
Proof.
  intros. rewrite Z.quot_div_nonneg by lia. pose proof (Z.div_mod b 64). pose proof (Z.mod_pos_bound b 64). lia.
Qed.

Lemma quot128_bounds : forall b, 0 <= b -> 128 * Z.quot b 128 <= b < 128 * Z.quot b 128 + 128.
Proof.
  intros. rewrite Z.quot_div_nonneg by lia. pose proof (Z.div_mod b 128). pose proof (Z.mod_pos_bound b 128). lia.
Qed.

Lemma quot64_unique : forall b q, 0 <= b -> 64 * q <= b -> b < 64 * q + 64 -> Z.quot b 64 = q.
Proof.
  intros. pose proof (quot64_bounds b H). nia.
Qed.

(* A-output extension: positions < 64*(b quot 64) use clampMM, positions >= it use clampmM *)
Lemma a_out_step_MM : forall lo hi b L K n, 0 <= K -> 0 <= n -> K + n <= 64 * Z.quot b 64 ->
  a_out lo hi b L (K + n) = a_out lo hi b L K ++ vgen (fun i => clampMM (Znth (K + i) L 0) lo hi) n.
Proof.
  intros. unfold a_out. rewrite vgen_app by lia. f_equal. apply vgen_ext. intros i Hi.
  unfold a_el. replace (K + i <? 64 * Z.quot b 64) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma a_out_step_mM : forall lo hi b L K n, 0 <= K -> 0 <= n -> 64 * Z.quot b 64 <= K ->
  a_out lo hi b L (K + n) = a_out lo hi b L K ++ vgen (fun i => clampmM (Znth (K + i) L 0) lo hi) n.
Proof.
  intros. unfold a_out. rewrite vgen_app by lia. f_equal. apply vgen_ext. intros i Hi.
  unfold a_el. replace (K + i <? 64 * Z.quot b 64) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma a_out_zero : forall lo hi b L, a_out lo hi b L 0 = nil.
Proof. reflexivity. Qed.

(* ---- A vs B: equal for lo <= hi, position dependent for lo > hi ---- *)
Lemma clamp_eq : forall x lo hi, lo <= hi -> clampMM x lo hi = clampmM x lo hi.
Proof. intros. unfold clampMM, clampmM. lia. Qed.

Lemma clampMM_inv : forall x lo hi, hi < lo -> clampMM x lo hi = hi.
Proof. intros. unfold clampMM. lia. Qed.

Lemma clampmM_inv : forall x lo hi, hi < lo -> clampmM x lo hi = lo.
Proof. intros. unfold clampmM. lia. Qed.

Lemma a_out_eq_b8s : forall lo hi b L k, lo <= hi -> a_out lo hi b L k = b8s_out lo hi b L k.
Proof.
  intros. unfold a_out, b8s_out. apply vgen_ext. intros i Hi.
  unfold a_el, b8s_el. rewrite !(clamp_eq _ lo hi H). destruct (_ <? _), (_ <? _); reflexivity.
Qed.

Lemma a_out_eq_b8u : forall lo hi b L k, lo <= hi -> a_out lo hi b L k = b8u_out lo hi b L k.
Proof.
  intros. unfold a_out, b8u_out. apply vgen_ext. intros i Hi.
  unfold a_el, b8u_el. rewrite !(clamp_eq _ lo hi H). destruct (_ <? _); reflexivity.
Qed.

(* s8: batch = 64 (first 64 outputs): A uses clampMM, B (128-cut) uses clampmM; position 0 differs *)
Lemma a_ne_b8s : forall lo hi L, hi < lo -> a_out lo hi 64 L 1 <> b8s_out lo hi 64 L 1.
Proof.
  intros lo hi L H E.
  assert (E0 : Znth 0 (a_out lo hi 64 L 1) 0 = Znth 0 (b8s_out lo hi 64 L 1) 0) by (rewrite E; reflexivity).
  unfold a_out, b8s_out in E0. rewrite !Znth_vgen in E0 by lia.
  assert (HA : a_el lo hi 64 L 0 = clampMM (Znth 0 L 0) lo hi) by reflexivity.
  assert (HB : b8s_el lo hi 64 L 0 = clampmM (Znth 0 L 0) lo hi) by reflexivity.
  rewrite HA, HB, clampMM_inv, clampmM_inv in E0 by assumption. lia.
Qed.

(* u8: batch = 1: A tail uses clampmM, B (clampMM everywhere) differs at position 0 *)
Lemma a_ne_b8u : forall lo hi L, hi < lo -> a_out lo hi 1 L 1 <> b8u_out lo hi 1 L 1.
Proof.
  intros lo hi L H E.
  assert (E0 : Znth 0 (a_out lo hi 1 L 1) 0 = Znth 0 (b8u_out lo hi 1 L 1) 0) by (rewrite E; reflexivity).
  unfold a_out, b8u_out in E0. rewrite !Znth_vgen in E0 by lia.
  assert (HA : a_el lo hi 1 L 0 = clampmM (Znth 0 L 0) lo hi) by reflexivity.
  assert (HB : b8u_el lo hi 1 L 0 = clampMM (Znth 0 L 0) lo hi) by reflexivity.
  rewrite HA, HB, clampMM_inv, clampmM_inv in E0 by assumption. lia.
Qed.
