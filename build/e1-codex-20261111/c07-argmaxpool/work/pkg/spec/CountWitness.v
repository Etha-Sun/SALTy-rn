(* Historical narrow-counter B (original / NaN-only variant), before MSG-02h.
   L1 arithmetic/control and scan-model evidence only.
   Not a QCP VC_Correct theorem and not a proof of the C-to-model bridge.
   Model.v is copied unchanged from the old argmaxpool proof package;
   no old intrinsic contracts or fixed-VL helper are used here. *)
From Coq Require Import ZArith List Lia.
From CountProof Require Import Model.
Import ListNotations.
Open Scope Z_scope.

Definition pool_count : Z := 2147483649.
Definition one : fp32 := fp32_of_bits 1065353216.
Definition two : fp32 := fp32_of_bits 1073741824.
Definition zero : fp32 := fp32_of_bits 0.
Definition original_count : Z := signed_last_nbits pool_count 32.
Definition repaired_a_count : Z := signed_last_nbits pool_count 64.
Definition unchanged_b_remaining : Z := signed_last_nbits pool_count 32 - 1.

Example counts_at_witness :
  original_count = -2147483647 /\
  repaired_a_count = pool_count /\
  unchanged_b_remaining = -2147483648.
Proof. vm_compute; repeat split; reflexivity. Qed.

Example sizes_fit_64_bit :
  0 < pool_count < 2^63 /\ 0 < 8 * pool_count < 2^64.
Proof. vm_compute; repeat split; reflexivity. Qed.

Example last_nine_way_tile : pool_count mod 9 = 3.
Proof. vm_compute; reflexivity. Qed.

(* The actual maxpool init formula with input_width=2, padding_left=K-2,
   pool_width=K, no dilation. The first K-1 pointers select pixel 0;
   only the final pointer selects pixel 1. *)
Definition mapped_pixel (x : Z) : Z :=
  Z.min (Z.max (x - (pool_count - 2)) 0) 1.
Lemma all_earlier_pointers : forall x,
  0 <= x < pool_count - 1 -> mapped_pixel x = 0.
Proof.
  intros x H; unfold mapped_pixel.
  rewrite Z.max_r by lia. reflexivity.
Qed.
Example final_pointer : mapped_pixel (pool_count - 1) = 1.
Proof. vm_compute; reflexivity. Qed.

(* These branch expressions retain an arbitrary result for the skipped
   body. Thus the collapse does not assume any behavior of that body. *)
Definition original_a_branch (old body : fp32 * Z) : fp32 * Z :=
  if Z.ltb 0 original_count then body else old.
Definition b_branch (body : fp32 * Z) : fp32 * Z :=
  if Z.ltb 0 unchanged_b_remaining then body else (one, 0).
Definition observe (p : fp32 * Z) : Z * Z :=
  (bits_of_fp32 (fst p), snd p).
Lemma original_a_skips : forall old body, original_a_branch old body = old.
Proof. intros; reflexivity. Qed.
Lemma b_skips_remaining : forall body, b_branch body = (one, 0).
Proof. intros; reflexivity. Qed.

Theorem original_pair_counterexample : forall body,
  observe (original_a_branch (zero, 3735928559) body) = (0, 3735928559) /\
  observe (b_branch body) = (1065353216, 0).
Proof. intros; rewrite original_a_skips, b_skips_remaining;
       vm_compute; split; reflexivity. Qed.

Definition late_scan (prefix : list Z) : fp32 * Z :=
  ap_scan (map (fun i => (one, i)) prefix ++ [(two, pool_count - 1)]) (one, 0).
Lemma late_scan_result : forall prefix,
  late_scan prefix = (two, pool_count - 1).
Proof.
  intro prefix; unfold late_scan.
  rewrite ap_scan_app, ap_scan_uniform.
  change (ap_step (one, 0) (two, pool_count - 1) = (two, pool_count - 1)).
  vm_compute; reflexivity.
Qed.
Lemma lower_value_step : forall i j,
  ap_step (two, i) (one, j) = (two, i).
Proof. intros; unfold ap_step, ap_gt_mask, one, two; vm_compute; reflexivity. Qed.
Lemma lower_value_tail : forall padding i,
  ap_scan (map (fun j => (one, j)) padding) (two, i) = (two, i).
Proof.
  induction padding; intros; simpl; [reflexivity|].
  rewrite lower_value_step; apply IHpadding.
Qed.
Theorem nine_way_fallback_does_not_change_result : forall prefix padding,
  ap_scan ((map (fun i => (one, i)) prefix ++ [(two, pool_count - 1)]) ++
           map (fun i => (one, i)) padding) (one, 0) = (two, pool_count - 1).
Proof.
  intros; rewrite ap_scan_app.
  change (ap_scan (map (fun i => (one, i)) padding) (late_scan prefix) = (two, pool_count - 1)).
  rewrite late_scan_result; apply lower_value_tail.
Qed.
Lemma witness_length : forall prefix,
  Z.of_nat (length prefix) = pool_count - 2 ->
  Z.of_nat (length (map (fun i => (one, i)) prefix ++ [(two, pool_count - 1)])) + 1 = pool_count.
Proof.
  intros prefix H; rewrite app_length, map_length.
  change (Z.of_nat (length prefix + 1) + 1 = pool_count).
  rewrite Nat2Z.inj_add; simpl; lia.
Qed.
Theorem a_prefix_of_the_required_length_exists :
  exists prefix : list Z, Z.of_nat (length prefix) = pool_count - 2.
Proof.
  exists (repeat 0 (Z.to_nat (pool_count - 2))).
  rewrite repeat_length, Z2Nat.id; unfold pool_count; lia.
Qed.
Theorem repaired_scan_observation : forall prefix,
  observe (late_scan prefix) = (1073741824, 2147483648).
Proof. intros; rewrite late_scan_result; vm_compute; reflexivity. Qed.
Theorem nan_only_pair_model_counterexample : forall prefix body,
  observe (late_scan prefix) <> observe (b_branch body).
Proof.
  intros; rewrite repaired_scan_observation, b_skips_remaining.
  vm_compute; discriminate.
Qed.

Print Assumptions counts_at_witness.
Print Assumptions sizes_fit_64_bit.
Print Assumptions all_earlier_pointers.
Print Assumptions final_pointer.
Print Assumptions original_pair_counterexample.
Print Assumptions nine_way_fallback_does_not_change_result.
Print Assumptions witness_length.
Print Assumptions a_prefix_of_the_required_length_exists.
Print Assumptions repaired_scan_observation.
Print Assumptions nan_only_pair_model_counterexample.
