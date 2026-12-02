(* Concrete numerical check using the published v1.6 models.
   This does not prove a C function body or the source-to-model correspondence. *)
From Coq Require Import ZArith List Lia.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Open Scope Z_scope.

Definition neon_zero_lane : Z :=
  NeonLib.nl_qmovn_s16
    (NeonLib.nl_qadd_s16
      (NeonLib.nl_qmovn_s32 (NeonLib.nl_rshl32 0 (-30))) 4).

Definition bopt_offset64 : Z := 4 * 2^30.
Definition bopt_offset32 : Z := RvvModel.u32 bopt_offset64.

(* Every lane is zero. N is the e32m8/e8m2 capacity at the three VLENs. *)
Definition bopt_zero_block (n : Z) : list Z :=
  let a8 := RvvModel.rv_vle_s8_list n (repeat 0 (Z.to_nat n)) in
  let a32 := RvvModel.rv_vsext_vf4_list n a8 in
  let base := RvvModel.rv_vmv_v_x_u32_list n bopt_offset32 in
  let acc1 := RvvModel.rv_vmadd32_list n a32 base 1048576 in
  let acc2 := RvvModel.rv_vmacc32_list n acc1 a32 1048576 in
  let v16 := RvvModel.rv_vnclip_32_16_general_list n acc2 30 0 in
  let v8 := RvvModel.rv_vnclip_16_8_general_list n v16 0 2 in
  RvvModel.rv_vmin_s8_list n (RvvModel.rv_vmax_s8_list n v8 (-128)) 127.

Lemma offset_wraps : bopt_offset64 = 4294967296 /\ bopt_offset32 = 0.
Proof. vm_compute. auto. Qed.

Lemma neon_zero_lane_is_four : neon_zero_lane = 4.
Proof. vm_compute. reflexivity. Qed.

Lemma bopt_zero_block_is_zero : forall n,
  In n [1; 32; 64; 128] -> bopt_zero_block n = repeat 0 (Z.to_nat n).
Proof.
  intros n H. simpl in H.
  destruct H as [H|[H|[H|[H|H]]]]; try contradiction;
    subst n; vm_compute; reflexivity.
Qed.

Theorem numerical_counterexample_all_profiles : forall n,
  In n [1; 32; 64; 128] ->
  neon_zero_lane <> hd 999 (bopt_zero_block n).
Proof.
  intros n H. rewrite neon_zero_lane_is_four, bopt_zero_block_is_zero by exact H.
  simpl in H. destruct H as [H|[H|[H|[H|H]]]]; try contradiction;
    subst n; vm_compute; discriminate.
Qed.

Print Assumptions offset_wraps.
Print Assumptions neon_zero_lane_is_four.
Print Assumptions bopt_zero_block_is_zero.
Print Assumptions numerical_counterexample_all_profiles.
