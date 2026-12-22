From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C23 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
(* lane 0 is a quiet NaN with payload 0x1234 (0x7fc01234); lanes 1..3 are the readable tail. *)
Definition Winput : list fp32 := [of32 2143294004;of32 0;of32 0;of32 0].
Definition Wden : list fp32 := [of32 1065353216;of32 1065353216;of32 1065353216;of32 1065353216].
Definition Wvf(N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
Theorem spec_witness : forall N,0<N ->
 0<4 /\ Z.rem 4 4=0 /\ vsl_ok N(Wvf N) /\ div_len 1 Winput Wden /\
 isnan32 (bits32 (Znth 0 Winput (of32 0))) = true /\
 div_values 1 Winput Wden=[of32 2143289344] /\
 div_related 1 Winput Wden [of32 2143294004] /\
 outputs_related 1 [of32 2143294004] [of32 2143289344].
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split;[split;reflexivity|].
 split;[vm_compute;reflexivity|].
 split;[vm_compute;reflexivity|].
 split.
 - split;[reflexivity|]. intros j Hj. assert(j=0)by lia;subst j. vm_compute. right. split;reflexivity.
 - split;[reflexivity|]. split;[reflexivity|]. intros j Hj. assert(j=0)by lia;subst j.
   right. split;vm_compute;reflexivity.
Qed.
Print Assumptions spec_witness.
