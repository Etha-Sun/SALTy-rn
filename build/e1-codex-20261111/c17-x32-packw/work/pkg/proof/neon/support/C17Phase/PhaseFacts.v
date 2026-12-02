From Coq Require Import ZArith List Lia Ring.
From AUXLib Require Import int_auto.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress.
Local Open Scope Z_scope.
Lemma c17_current_tile : forall nc n,0<=n<=nc -> (nc-n) mod 2=0 ->
 0<=Z.quot(nc-n)2 /\ 2*Z.quot(nc-n)2+n=nc.
Proof.
 intros nc n H Hmod. rewrite zdiv_equiv by lia.
 pose proof(Z.div_mod(nc-n)2 ltac:(lia)). rewrite Hmod in H0;lia.
Qed.
Lemma c17_pair_header : forall F W G O group tile,
 pw_program_storage F W G -> 0<=group -> 0<=tile -> 2*tile+2<=pw_channels G ->
 c17_header F G group tile (pw_tile_state F G O group tile)=
 pw_header_run F(pw_bias_at G group(2*tile))(pw_tile_output G group tile)2(pw_tile_state F G O group tile).
Proof.
 intros. rewrite(pw_header_at_tile F W G group tile 2)by assumption.
 unfold c17_header. destruct(Z.ltb_spec(2*tile+1)(pw_channels G));[reflexivity|lia].
Qed.
Lemma c17_odd_header : forall F W G O group tile,
 pw_program_storage F W G -> 0<=group -> 0<=tile -> 2*tile+1=pw_channels G ->
 c17_header F G group tile (pw_tile_state F G O group tile)=
 pw_header_run F(pw_bias_at G group(2*tile))(pw_tile_output G group tile)1(pw_tile_state F G O group tile).
Proof.
 intros. rewrite(pw_header_at_tile F W G group tile 1)by assumption.
 unfold c17_header. destruct(Z.ltb_spec(2*tile+1)(pw_channels G));[lia|reflexivity].
Qed.
Lemma c17_pair_progress_zero : forall F G O group tile,
 c17_pair_progress F G O group tile 0=c17_header F G group tile(pw_tile_state F G O group tile).
Proof. intros;unfold c17_pair_progress;apply pw_pair_run_zero. Qed.
Lemma c17_odd_progress_step : forall F G O group tile done,0<=done ->
 pw_output_put(c17_odd_progress F G O group tile done)
 (pw_tile_output G group tile+8+8*done)(pw_get F(pw_tile_weight G group tile+4*done))=
 c17_odd_progress F G O group tile(done+1).
Proof. intros;unfold c17_odd_progress;rewrite pw_odd_run_step by assumption;reflexivity. Qed.
Lemma c17_odd_progress_zero : forall F G O group tile,
 c17_odd_progress F G O group tile 0=c17_header F G group tile(pw_tile_state F G O group tile).
Proof. intros;unfold c17_odd_progress;apply pw_odd_run_zero. Qed.
Print Assumptions c17_current_tile.
Print Assumptions c17_pair_header.
Print Assumptions c17_odd_header.
Print Assumptions c17_odd_progress_step.
