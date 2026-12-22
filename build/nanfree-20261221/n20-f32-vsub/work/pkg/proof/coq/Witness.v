From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C20 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
(* Witness inputs with NaN: X[0] is a quiet NaN with payload 0x401234, Y[0] = 1.0, and the
   remaining cells are Inf and -Inf, so that Inf - Inf = NaN occurs as well. *)
Definition WX : list fp32 := [of32 2143294004;of32 0;of32 0;of32 0].
Definition WY : list fp32 := [of32 1065353216;of32 0;of32 0;of32 0].
Definition WX2 : list fp32 := [of32 2139095040;of32 0;of32 0;of32 0].
Definition WY2 : list fp32 := [of32 2139095040;of32 0;of32 0;of32 0].
Definition Wvf(N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
(* Preconditions of equivalent (lengths, vsl_ok, positivity/alignment) hold for NaN inputs;
   the result relation outputs_related holds on the exact lists. *)
Theorem spec_witness : forall N,0<N ->
 0<4 /\ Z.rem 4 4=0 /\ vsl_ok N(Wvf N) /\
 Zlength WX = 1+3 /\ Zlength WY = 1+3 /\
 isnan (bits32 (Znth 0 WX (of32 0))) = true /\
 sub_values 1 WX WY = [of32 (rv_fsub 2143294004 1065353216)] /\
 outputs_related 1 (sub_values 1 WX WY) (sub_values 1 WX WY).
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split;[reflexivity|]. split;[reflexivity|]. split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|apply outputs_related_self;apply sub_values_length;lia].
Qed.
(* Inf - Inf: both inputs are infinities, the result is a NaN. *)
Theorem spec_witness_inf : forall N,0<N ->
 vsl_ok N(Wvf N) /\ Zlength WX2 = 1+3 /\ Zlength WY2 = 1+3 /\
 isnan (bits32 (Znth 0 (sub_values 1 WX2 WY2) (of32 0))) = true /\
 outputs_related 1 (sub_values 1 WX2 WY2) (sub_values 1 WX2 WY2).
Proof.
 intros N HN. split;[apply witness_vsl_ok;assumption|].
 split;[reflexivity|]. split;[reflexivity|]. split;[vm_compute;reflexivity|].
 apply outputs_related_self;apply sub_values_length;lia.
Qed.
Print Assumptions spec_witness.
Print Assumptions spec_witness_inf.
