From Coq Require Import ZArith.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Theorem original_nan_lane_difference :
 nl_fsqrt 2139095041=2143289345 /\ rv_fsqrt 2139095041=2143289344 /\
 nl_fsqrt 2139095041<>rv_fsqrt 2139095041.
Proof. vm_compute;repeat split;congruence. Qed.
Print Assumptions original_nan_lane_difference.
