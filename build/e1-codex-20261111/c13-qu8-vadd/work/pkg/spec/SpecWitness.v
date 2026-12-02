(* Pure Require witness, paired with the real C/QEMU invocation c=0,n=2.
   The native harness supplies distinct static buffers and the original init
   body. This theorem does not claim to construct an abstract C heap layout. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From VektoRvv Require Import RvvModel.
From C13 Require Import Quantized.
Import ListNotations.
Local Open Scope Z_scope.

Definition WA : list Z := repeat 0 9.
Definition WB : list Z := repeat 0 9.
Definition WOUT : list Z := [0;0].
Definition wvf (N a:Z) := Z.min a N.
Lemma witness_vsl : forall N, 0<N -> vsl_ok N (wvf N).
Proof.
 intros N HN a Ha. unfold wvf,vsetvl_rel.
 destruct (Z_le_gt_dec a N).
 - rewrite Z.min_l by lia. left. lia.
 - rewrite Z.min_r by lia.
   destruct (Z_lt_ge_dec a (2*N)); [right;left|right;right]; lia.
Qed.

Theorem spec_witness : forall N, 0<N ->
 0<2 /\ 2<=18446744073709551608 /\
 4096<>0 /\ 8192<>0 /\ 16384<>0 /\ 32768<>0 /\ 65536<>0 /\
 0<=1 /\ 1<=255 /\ 0<=0 /\ 0<=255 /\
 -2097152<=1048576 /\ 1048576<=2097152 /\
 -2097152<=1048576 /\ 1048576<=2097152 /\
 12<=20 /\ 20<=30 /\ 0<=0 /\ 0<=255 /\
 0<=0 /\ 0<=255 /\ 0<=255 /\ 255<=255 /\
 -2147483648<= -524288 /\ -524288<=2147483647 /\
 vsl_ok N (wvf N) /\ Zlength WA=2+7 /\ Zlength WB=2+7 /\
 c13_values 2 1 0 1048576 1048576 20 0 0 255 WA WB=WOUT.
Proof.
 intros N HN. repeat split; try lia.
 all: first [apply witness_vsl; lia | vm_compute; reflexivity].
Qed.
Print Assumptions witness_vsl.
Print Assumptions spec_witness.
