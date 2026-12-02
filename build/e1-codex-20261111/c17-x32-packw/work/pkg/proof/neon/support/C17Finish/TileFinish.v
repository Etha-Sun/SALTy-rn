From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Phase Require Import PhaseFacts.
From C17Packw Require Import RvvProgress.
Local Open Scope Z_scope.
Lemma c17_tile_pointer_next : forall F W G group tile,
 pw_program_storage F W G -> 0<=group<pw_groups G ->0<=tile<pw_tiles G ->
 unsigned_last_nbits(unsigned_last_nbits(pw_tile_output G group tile+8+8*pw_depth G)64+pw_extra_bytes G)64=
 pw_tile_output G group(tile+1).
Proof.
 intros. pose proof(pw_tile_advance F W G group tile H H0 H1)as Ha.
 pose proof(pw_count_products_bounds F W G H)as[Htwice Hprod].
 rewrite(pw_u64_value _ Htwice)in Ha.
 replace(pw_tile_output G group tile+(2+2*pw_depth G)*4)with(pw_tile_output G group tile+8+8*pw_depth G)in Ha by ring.
 exact Ha.
Qed.
Lemma c17_pair_finish : forall F W G O group tile,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->2*tile+2<=pw_channels G ->
 c17_pair_progress F G O group tile(pw_depth G)=pw_tile_state F G O group(tile+1).
Proof.
 intros. unfold c17_pair_progress.
 rewrite c17_pair_header with(W:=W)by(assumption||lia).
 rewrite pw_pair_tile_progress with(W:=W)by(assumption||lia).
 reflexivity.
Qed.
Print Assumptions c17_tile_pointer_next.
Print Assumptions c17_pair_finish.

Lemma c17_odd_finish : forall F W G O group tile,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->2*tile+1=pw_channels G ->
 c17_odd_progress F G O group tile(pw_depth G)=pw_group_state F G O(group+1).
Proof.
 intros. unfold c17_odd_progress.
 rewrite c17_odd_header with(W:=W)by(assumption||lia).
 rewrite pw_odd_tile_progress with(W:=W)by(assumption||lia).
 rewrite(pw_tile_finished_odd G tile ltac:(pose proof(pw_storage_sizes F W G H);lia)ltac:(lia)).
 symmetry;apply pw_group_state_step;lia.
Qed.
Print Assumptions c17_odd_finish.
