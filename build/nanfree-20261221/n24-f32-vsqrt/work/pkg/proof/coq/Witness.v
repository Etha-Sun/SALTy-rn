From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel RvvNan.
From NeonLib Require Import NeonLib NeonLibFacts.
From C24 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
(* batch = 20, so n = 5 active lanes plus 3 readable padding cells.
   Active lanes: a NaN (0x7fd77afd), -1.0, -0.0, +Inf, 4.0; padding holds -Inf and zeros. *)
Definition Winput : list fp32 :=
 map of32 [2144828157; 3212836864; 2147483648; 2139095040; 1082130432; 4286578688; 0; 0].
Definition Wvf(N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
(* The NEON-side output list of the witness, from the NEON FSQRT model lane by lane. *)
Definition Wneon : list fp32 :=
 map (fun x => of32 (nl_fsqrt x)) [2144828157; 3212836864; 2147483648; 2139095040; 1082130432].
Lemma witness_related : sqrt_related 5 Winput Wneon.
Proof.
 split;[reflexivity|]. intros i Hi.
 assert (i=0\/i=1\/i=2\/i=3\/i=4) as Hc by lia.
 destruct Hc as [ -> | [ -> | [ -> | [ -> | -> ] ] ] ]; vm_compute;
 first [left;reflexivity|right;split;reflexivity].
Qed.
Theorem spec_witness : forall N,0<N ->
 0<20 /\ Z.rem 20 4=0 /\ vsl_ok N(Wvf N) /\ Zlength Winput=5+3 /\
 isnan32 (bits32 (Znth 0 Winput (of32 0)))=true /\
 isnan32 (rv_fsqrt (bits32 (Znth 1 Winput (of32 0))))=true /\
 sqrt_related 5 Winput Wneon /\ outputs_related 5 Wneon (sqrt_values 5 Winput).
Proof.
 intros N HN.
 split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split;[reflexivity|]. split;[reflexivity|]. split;[reflexivity|].
 split;[apply witness_related|]. apply related_outputs;[lia|apply witness_related].
Qed.
Print Assumptions spec_witness.
