From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From C21 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Wvf(N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
(* Non-emptiness witness with NaN inputs: batch = 8 (n = 2). Lane 0 has a quiet-NaN input
   (0x7fc01234) times 1.0; lane 1 is +Inf * 0, a NaN generated from non-NaN inputs.
   Inputs have n+3 = 5 readable cells. No NaN-freedom condition is needed or assumed. *)
Definition WX : list fp32 := [of32 2143294004; of32 2139095040; of32 0; of32 0; of32 0].
Definition WY : list fp32 := [of32 1065353216; of32 0; of32 0; of32 0; of32 0].
Theorem spec_witness : forall N,0<N ->
 0<8 /\ Z.rem 8 4=0 /\ vsl_ok N(Wvf N) /\ mul_len 2 WX WY /\
 isnan32 (bits32 (Znth 0 WX (of32 0))) = true /\
 isnan32 (bits32 (Znth 0 WY (of32 0))) = false /\
 isnan32 (bits32 (Znth 1 WX (of32 0))) = false /\
 isnan32 (bits32 (Znth 1 WY (of32 0))) = false /\
 isnan32 (bits32 (Znth 1 (mul_values 2 WX WY) (of32 0))) = true /\
 mul_related 2 WX WY (mul_values 2 WX WY) /\
 outputs_related 2 (mul_values 2 WX WY) (mul_values 2 WX WY).
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split;[split;reflexivity|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|].
 split;[apply mul_related_self;lia|].
 split;[apply mul_values_length;lia|]. split;[apply mul_values_length;lia|].
 intros j Hj. apply observed_self.
Qed.
Print Assumptions spec_witness.
