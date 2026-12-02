(* Non-emptiness of `equivalent` (spec.c): the concrete call of Witness.v (scale 1/0.0235, zp -77, 45 inputs, batch 180) extended by the 4
   padding floats the NEON contract owns (XNN_OOB_READS) satisfies every conjunct of the precondition exactly as stated in spec.c
   (input address 4096 for the E-addr conjunct, output addresses 65536 and 131072 for the non-null conjuncts), and the two output lists coincide and equal the bytes the real kernels print. *)
From Coq Require Import ZArith List Lia.
Import ListNotations.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From CvtLanes Require Import LaneBase RvvLanes NeonLanes RvvSpec CvtCond NeonBridge Witness NeonArrays.
From VektoSpec Require Import observation.
Local Open Scope Z_scope.

Definition WPAD : list fp32 := [of32 0; of32 0; of32 0; of32 0].
Definition WAP : list fp32 := WA ++ WPAD.
Definition Wbatch : Z := 180.
Definition Winput : Z := 4096.
Definition Wout_neon : Z := 65536.
Definition Wout_rvv : Z := 131072.

Lemma wap_head : sublist 0 (Z.shiftr Wbatch 2) WAP = WA. Proof. vm_compute. reflexivity. Qed.

Theorem spec_witness :
  0 <= Wbatch /\ Wbatch <> 0 /\ Wbatch mod 4 = 0 /\ Wbatch <= 9223372036854775807 /\
  Winput <> 0 /\ Wout_neon <> 0 /\ Wout_rvv <> 0 /\ 0 <= Winput /\ Winput + 4 * (Z.shiftr Wbatch 2 + 4) * 4 <= 2 * 9223372036854775807 + 2 /\
  Zlength WAP = Z.shiftr Wbatch 2 + 4 /\ -128 <= WZP /\ WZP <= 127 /\
  no_nan_prod WSC (sublist 0 (Z.shiftr Wbatch 2) WAP) /\
  outputs_related (cvt_neon_list WZP WSC (sublist 0 (Z.shiftr Wbatch 2) WAP)) (cvt_rvv_list WZP WSC (sublist 0 (Z.shiftr Wbatch 2) WAP)) /\
  cvt_neon_list WZP WSC (sublist 0 (Z.shiftr Wbatch 2) WAP) = WOUT.
Proof.
  rewrite wap_head.
  assert (Hs : Z.shiftr Wbatch 2 = 45) by reflexivity.
  rewrite Hs.
  unfold Wbatch, Winput, Wout_neon, Wout_rvv.
  repeat split; try lia; try (unfold WZP; lia).
  all: first [ exact witness_no_nan
             | exact witness_neon_out
             | (unfold outputs_related; rewrite witness_neon_out, witness_rvv_out; reflexivity)
             | (vm_compute; reflexivity) ].
Qed.
