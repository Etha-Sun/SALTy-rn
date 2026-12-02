(* Arithmetic models use only the pinned v1.1 library functions.
   These are numerical models, not certificates of the C function bodies. *)
From Coq Require Import ZArith List.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From VektoRvv Require Import RvvModel.
Import ListNotations.
Local Open Scope Z_scope.
Definition neon_lane (bias i0 k0 i1 k1 i2 k2 lo hi : Z) : Z :=
 nl_fmin (nl_fmax (nl_fadd (nl_fma (nl_fma bias i0 k0) i2 k2)
                                      (nl_fmul i1 k1)) lo) hi.
Definition bopt_lane (bias i0 k0 i1 k1 i2 k2 lo hi : Z) : Z :=
 rv_fmin (rv_fmax (rv_ffma i2 k2 (rv_ffma i1 k1 (rv_ffma i0 k0 bias))) lo) hi.
Definition finite_witness_A := neon_lane 1266679808 0 0 3414163456 1065353216 1065353216 1065353216 3422552064 1275068416.
Definition finite_witness_B := bopt_lane 1266679808 0 0 3414163456 1065353216 1065353216 1065353216 3422552064 1275068416.
Definition observed (a b : Z) : Prop :=
 fp32_eq (fp32_of_bits a) (fp32_of_bits b) \/
 (fp32_isNaN (fp32_of_bits a) /\ fp32_isNaN (fp32_of_bits b)).
Lemma finite_witness_A_bits : finite_witness_A = 0.
Proof. vm_compute. reflexivity. Qed.
Lemma finite_witness_B_bits : finite_witness_B = 1065353216.
Proof. vm_compute. reflexivity. Qed.
Theorem finite_schedules_not_related : ~ observed finite_witness_A finite_witness_B.
Proof.
 rewrite finite_witness_A_bits, finite_witness_B_bits.
 intros [H | [H _]]; vm_compute in H; discriminate.
Qed.
Print Assumptions finite_witness_A_bits.
Print Assumptions finite_witness_B_bits.
Print Assumptions finite_schedules_not_related.
