(* Static contract coverage analysis only. No memory is allocated or executed. *)
From Coq Require Import ZArith Lia.
From XtRvv Require Import NeonModel.
From VektoRvv Require Import RvvModel.
Local Open Scope Z_scope.

Lemma high_stride_public_arithmetic :
  let W:=1 in let H:=2 in let IS:=9223372036854775808 in
  let OS:=8 in let PI:=4096 in let PO:=32 in
  1<=W /\ 1<=H /\ 0<=IS<=18446744073709551615 /\
  0<=OS<=18446744073709551615 /\ IS mod 4=0 /\ OS mod 4=0 /\
  xt_strideok W H OS=1 /\ xt_strideok H W IS=1 /\
  0<=PI /\ 0<=PO /\
  PI+4*xt_nin W H IS<=18446744073709551615 /\
  PO+4*xt_nout W H OS<=18446744073709551615 /\
  PO+4*xt_nout W H OS<=PI /\
  PI<=PI+IS /\ PI+IS+4<=PI+4*xt_nin W H IS.
Proof. vm_compute. repeat split;discriminate. Qed.

Lemma high_stride_decodes_negative :
  rv_decode_ustride 9223372036854775808 = -9223372036854775808.
Proof. reflexivity. Qed.

Lemma high_stride_provider_window_unavailable : forall b,
  0<=b ->
  ~ (b<=4096+rv_stride_last 2 (rv_decode_ustride 9223372036854775808)).
Proof.
  intros b Hb. rewrite high_stride_decodes_negative.
  change (~ (b <= -9223372036854771712)). lia.
Qed.

Lemma high_stride_actual_second_row_mod64 :
  unsigned_last_nbits (4096 + rv_decode_ustride 9223372036854775808) 64
  = 4096+9223372036854775808.
Proof. reflexivity. Qed.

Print Assumptions high_stride_public_arithmetic.
Print Assumptions high_stride_provider_window_unavailable.
Print Assumptions high_stride_actual_second_row_mod64.
