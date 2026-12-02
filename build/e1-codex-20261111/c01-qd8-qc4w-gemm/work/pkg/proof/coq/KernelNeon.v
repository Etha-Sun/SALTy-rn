From Coq Require Import ZArith List Lia.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
From AUXLib Require Import ListLib.
Require Export KernelVectors.
Require Import NeonLib.NeonLib.
Import ListNotations Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Definition one_z (z:Z) :=[z].
Definition one_f (x:fp32) :=[x].
Definition neon_acc_group depth group p zp A :=
 VektoRvv.RvvModel.vgen 4 (fun j=>acc_prefix depth p zp (4*group+j) A).
Lemma int_single : forall (b z:Z),
 IntArray.full b 1 (one_z z) --||-- (b # Int |-> z).
Proof.
 intros;unfold one_z,IntArray.full,IntArray.seg,store_array,store_array_rec,StoreIntAsElement.storeA.
 cbn. repeat rewrite Z.add_0_r. split;entailer!.
Qed.
Lemma float_single : forall b x,
 FloatArray.full b 1 (one_f x) --||-- (b # Float |-> x).
Proof.
 intros;unfold one_f,FloatArray.full,FloatArray.seg,store_array,store_array_rec,StoreFloatAsElement.storeA.
 cbn. repeat rewrite Z.add_0_r. split;entailer!.
Qed.
Print Assumptions int_single.
Print Assumptions float_single.

Definition neon_tail8 nc :=nc mod 8.
Definition neon_tail4 nc :=nc mod 4.
Definition neon_tail2 nc :=nc mod 2.
