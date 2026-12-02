From Coq Require Import ZArith List Lia Ring.
From X32Packw Require Import MainFinalFacts.
From C17Packw Require Import RvvProgress RvvStoreFacts.
From C17Packw Require Import RunCommute.
From C17Finish Require Import TileFinish.
Local Open Scope Z_scope.
Lemma c17_tile_data_separate : forall F W G group tile,
 pw_program_storage F W G ->
 pw_tile_output G group tile+8+8*pw_depth G<=pw_tile_output G group(tile+1).
Proof. intros. pose proof(pw_storage_sizes F W G H).
 unfold pw_tile_output,pw_tile_bytes. nia. Qed.
Lemma c17_four_finish : forall F W G O group tile,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->2*tile+4<=pw_channels G ->
 c17_four_progress F G O group tile(pw_depth G)=pw_tile_state F G O group(tile+2).
Proof.
 intros F W G O group tile Hv Hg Ht Hchannels.
 pose proof(pw_storage_sizes F W G Hv)as Hsizes.
 unfold c17_four_progress.
 rewrite c17_run_header by (try lia;apply c17_tile_data_separate with(F:=F)(W:=W);assumption).
 fold(c17_pair_progress F G O group tile(pw_depth G)).
 rewrite(c17_pair_finish F W G O group tile Hv Hg Ht ltac:(lia)).
 fold(c17_pair_progress F G O group(tile+1)(pw_depth G)).
 rewrite(c17_pair_finish F W G O group(tile+1)Hv Hg ltac:(lia)ltac:(lia)).
 replace(tile+1+1)with(tile+2)by ring. reflexivity.
Qed.
Lemma c17_four_progress_zero : forall F G O group tile,
 c17_four_progress F G O group tile 0=
 c17_header F G group(tile+1)(c17_header F G group tile(pw_tile_state F G O group tile)).
Proof. intros. unfold c17_four_progress. rewrite !pw_pair_run_zero. reflexivity. Qed.
Lemma c17_four_progress_chunk : forall F W G O group tile done vl,
 pw_program_storage F W G ->0<=done ->0<=vl ->done+vl<=pw_depth G ->
 pw_pair_run vl F(pw_tile_weight G group(tile+1)+4*done)
 (pw_tile_weight G group(tile+1)+4*pw_depth G+4*done)
 (pw_tile_output G group(tile+1)+8+8*done)
 (pw_pair_run vl F(pw_tile_weight G group tile+4*done)
 (pw_tile_weight G group tile+4*pw_depth G+4*done)
 (pw_tile_output G group tile+8+8*done)
 (c17_four_progress F G O group tile done))=
 c17_four_progress F G O group tile(done+vl).
Proof.
 intros. unfold c17_four_progress.
 apply c17_pair_pair_chunk with(kc:=pw_depth G);try lia.
 pose proof(c17_tile_data_separate F W G group tile H). lia.
Qed.
Print Assumptions c17_four_finish.
Print Assumptions c17_four_progress_chunk.
Lemma c17_pair_progress_chunk : forall F G O group tile done vl,
 0<=done ->0<=vl ->
 pw_pair_run vl F(pw_tile_weight G group tile+4*done)
 (pw_tile_weight G group tile+4*pw_depth G+4*done)
 (pw_tile_output G group tile+8+8*done)
 (c17_pair_progress F G O group tile done)=
 c17_pair_progress F G O group tile(done+vl).
Proof. intros. unfold c17_pair_progress. symmetry. apply pw_pair_run_chunk;assumption. Qed.
Lemma c17_odd_progress_chunk : forall F G O group tile done vl,
 0<=done ->0<=vl ->
 pw_odd_run vl F(pw_tile_weight G group tile+4*done)
 (pw_tile_output G group tile+8+8*done)
 (c17_odd_progress F G O group tile done)=
 c17_odd_progress F G O group tile(done+vl).
Proof. intros. unfold c17_odd_progress. symmetry. apply pw_odd_run_chunk;assumption. Qed.
Print Assumptions c17_pair_progress_chunk.
Print Assumptions c17_odd_progress_chunk.

From C17Inner Require Import InnerGeometry.
Lemma c17_four_inner : forall F W G group tile done,
 pw_program_storage F W G ->0<=group<pw_groups G ->0<=tile ->
 2*tile+4<=pw_channels G ->0<=done<=pw_depth G ->
 pw_window F(pw_tile_weight G group tile+4*done)(pw_depth G-done) /\
 pw_window F(pw_tile_weight G group tile+4*pw_depth G+4*done)(pw_depth G-done) /\
 pw_window F(pw_tile_weight G group tile+8*pw_depth G+4*done)(pw_depth G-done) /\
 pw_window F(pw_tile_weight G group tile+12*pw_depth G+4*done)(pw_depth G-done) /\
 pw_write_window W(pw_tile_output G group tile+8+8*done)(2*(pw_depth G-done)) /\
 pw_write_window W(pw_tile_output G group(tile+1)+8+8*done)(2*(pw_depth G-done)).
Proof.
 intros F W G group tile done Hv Hg Ht Hchannels Hd.
 pose proof(pw_tile_pair_pre F W G group tile Hv Hg Ht ltac:(lia))as Hpre0.
 pose proof(pw_tile_pair_pre F W G group(tile+1)Hv Hg ltac:(lia)ltac:(lia))as Hpre1.
 pose proof(c17_pair_inner F W(pw_tile_weight G group tile)(pw_tile_weight G group tile+4*pw_depth G)
 (pw_tile_output G group tile+8)(pw_depth G)done Hpre0 Hd)as[Ha0[Hb0 Hp0]].
 pose proof(c17_pair_inner F W(pw_tile_weight G group(tile+1))(pw_tile_weight G group(tile+1)+4*pw_depth G)
 (pw_tile_output G group(tile+1)+8)(pw_depth G)done Hpre1 Hd)as[Ha1[Hb1 Hp1]].
 replace(pw_tile_weight G group(tile+1)+4*done)
 with(pw_tile_weight G group tile+8*pw_depth G+4*done)in Ha1 by(unfold pw_tile_weight;ring).
 replace(pw_tile_weight G group(tile+1)+4*pw_depth G+4*done)
 with(pw_tile_weight G group tile+12*pw_depth G+4*done)in Hb1 by(unfold pw_tile_weight;ring).
 repeat first[assumption|split].
Qed.
Print Assumptions c17_four_inner.
