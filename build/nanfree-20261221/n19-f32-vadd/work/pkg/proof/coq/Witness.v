From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From NeonLib Require Import NeonLib.
From C19 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
(* Witness with a NaN input: A = quiet NaN 0x7fc01234 (payload 0x1234), B = 1.0, n = 1 (batch = 4).
   NEON propagates the payload (0x7fc01234); RVV returns the canonical NaN (0x7fc00000): bits differ, observation holds. *)
Definition WX : list fp32 := [of32 2143294004;of32 0;of32 0;of32 0].
Definition WY : list fp32 := [of32 1065353216;of32 0;of32 0;of32 0].
Definition WL : list fp32 := [of32 (nl_fadd 2143294004 1065353216)].
Definition Wvf(N a:Z) := Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
Theorem spec_witness : forall N,0<N ->
 0<4 /\ Z.rem 4 4=0 /\ vsl_ok N(Wvf N) /\ add_len_ok 1 WX WY /\
 isnan (bits32 (Znth 0 WX (of32 0))) = true /\
 add_related 1 WX WY WL /\
 add_values 1 WX WY=[of32 2143289344] /\ WL=[of32 2143294004] /\ WL<>add_values 1 WX WY /\
 outputs_related 1 WL (add_values 1 WX WY).
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split;[split;reflexivity|].
 split;[vm_compute;reflexivity|].
 assert (HR : add_related 1 WX WY WL).
 { split;[reflexivity|]. intros j Hj. assert(j=0)by lia;subst j.
   right. split;vm_compute;reflexivity. }
 split;[exact HR|].
 assert (HV : add_values 1 WX WY=[of32 2143289344]) by (vm_compute;reflexivity).
 assert (HW : WL=[of32 2143294004]) by (vm_compute;reflexivity).
 split;[exact HV|]. split;[exact HW|].
 split.
 - rewrite HV,HW. intros E. apply (f_equal (fun l => bits32 (Znth 0 l (of32 0)))) in E.
   revert E. vm_compute. discriminate.
 - apply add_related_outputs;[lia|exact HR].
Qed.
Print Assumptions spec_witness.
