(* A semantic diagnostic using the pinned v1.1 library, not a C body proof. *)
From Coq Require Import ZArith List Bool.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.

Definition observed_bits (a b : Z) : Prop :=
  a = b \/
  (NeonLib.iszero a && NeonLib.iszero b = true) \/
  (NeonLib.isnan a && NeonLib.isnan b = true).

Definition arm_one (a w bias lo hi : Z) : Z :=
  NeonLib.nl_fmax (NeonLib.nl_fmin (NeonLib.nl_fmla bias a w) hi) lo.
Definition rvv_one (a w bias lo hi : Z) : Z :=
  RvvModel.rv_fmax (RvvModel.rv_fmin (RvvModel.rv_ffma a w bias) hi) lo.

Example zero_inf_original_inputs_non_nan :
  map NeonLib.isnan [0;2139095040;0;3212836864;1065353216] = repeat false 5.
Proof. vm_compute; reflexivity. Qed.
Example zero_inf_fma_and_clamp :
  arm_one 0 2139095040 0 3212836864 1065353216 = 2143289344 /\
  rvv_one 0 2139095040 0 3212836864 1065353216 = 1065353216.
Proof. vm_compute; split; reflexivity. Qed.
Example zero_inf_not_observed :
  ~ observed_bits
     (arm_one 0 2139095040 0 3212836864 1065353216)
     (rvv_one 0 2139095040 0 3212836864 1065353216).
Proof. vm_compute; intuition discriminate. Qed.

(* The Bopt zero branch skips the FMA and clamps the untouched bias. *)
Example zero_branch_inf_not_observed :
  ~ observed_bits
     (arm_one 0 2139095040 0 3212836864 1065353216)
     (RvvModel.rv_fmax (RvvModel.rv_fmin 0 1065353216) 3212836864).
Proof. vm_compute; intuition discriminate. Qed.

(* A finite counterexample when zero's contents are left unconstrained. *)
Example nonzero_zero_buffer_all_finite :
  map (fun z => NeonLib.fexp z <? 255)
      [1065353216;1065353216;0;3221225472;1073741824] = repeat true 5.
Proof. vm_compute; reflexivity. Qed.
Example nonzero_zero_buffer_not_observed :
  ~ observed_bits
     (arm_one 1065353216 1065353216 0 3221225472 1073741824)
     (RvvModel.rv_fmax (RvvModel.rv_fmin 0 1073741824) 3221225472).
Proof. vm_compute; intuition discriminate. Qed.

Print Assumptions zero_inf_original_inputs_non_nan.
Print Assumptions zero_inf_fma_and_clamp.
Print Assumptions zero_inf_not_observed.
Print Assumptions zero_branch_inf_not_observed.
Print Assumptions nonzero_zero_buffer_all_finite.
Print Assumptions nonzero_zero_buffer_not_observed.
