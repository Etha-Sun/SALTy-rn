From Coq Require Import ZArith.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.
Theorem original_nan_lane_difference :
 nl_fmul 2143294004 1065353216=2143294004 /\
 rv_fmul 2143294004 1065353216=2143289344 /\
 nl_fmul 2143294004 1065353216<>rv_fmul 2143294004 1065353216.
Proof. vm_compute;repeat split;congruence. Qed.
Print Assumptions original_nan_lane_difference.
