From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C28 Require Import Model Observation.
Import ListNotations.
Local Open Scope Z_scope.
Definition Winput:list fp32:=[of32 0;of32 0;of32 0;of32 0;of32 0].
Definition Wvf(N a:Z):=Z.min N a.
Lemma witness_vsl_ok : forall N,0<N -> vsl_ok N(Wvf N).
Proof.
 intros N HN a Ha. unfold Wvf,vsetvl_rel. destruct(Z_le_dec a N).
 - rewrite Z.min_r by lia. left;auto.
 - rewrite Z.min_l by lia. destruct(Z_lt_dec a(2*N));[right;left|right;right];lia.
Qed.
Theorem spec_witness : forall N,0<N ->
 0<4 /\ Z.rem 4 4=0 /\ vsl_ok N(Wvf N) /\ cm_ok 1 Winput Winput /\
 cm_piece 0 0 1 1 Winput Winput=[of32 0] /\
 cm_piece 1 0 1 1 Winput Winput=[of32 0] /\
 outputs_related 1 [of32 0] [of32 0].
Proof.
 intros N HN. split;[lia|]. split;[reflexivity|]. split;[apply witness_vsl_ok;assumption|].
 split.
 - unfold cm_ok. split;[reflexivity|]. split;[reflexivity|].
   intros j Hj.
   assert(j=0)by lia.
   subst j.
   repeat (apply Forall_cons;[vm_compute;reflexivity|]).
   constructor.
 - split;[vm_compute;reflexivity|]. split;[vm_compute;reflexivity|].
   apply outputs_related_self;reflexivity.
Qed.
Print Assumptions spec_witness.
