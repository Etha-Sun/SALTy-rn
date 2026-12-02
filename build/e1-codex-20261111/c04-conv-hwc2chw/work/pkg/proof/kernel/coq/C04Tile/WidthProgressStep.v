(* Full-tile progress, including exact equality outside the write window. *)
From Coq Require Import ZArith List Bool Lia Logic.FunctionalExtensionality.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Actual Require Import InitialFacts PixelRaw RegisterObservation.
From C04Tile Require Import GenericTileModel WidthObservedOpaque TileFrame.
Local Open Scope Z_scope.
Lemma width_zero_unwritten : forall output hs cs cn finish y block p,
 width_written output hs cs cn finish y block 0 p=false.
Proof.
 intros;apply Bool.not_true_is_false;intro HT;unfold width_written in HT.
 repeat rewrite Bool.andb_true_iff in HT;repeat rewrite Z.leb_le in HT;repeat rewrite Z.ltb_lt in HT;lia.
Qed.
Lemma width_state_zero : forall F O input zero weights output h n top cn hs cs finish y block lo hi,
 width_state F O input zero weights output h n top cn hs cs finish y block 0 lo hi=O.
Proof. intros;apply functional_extensionality;intro p;unfold width_state;rewrite width_zero_unwritten;reflexivity. Qed.
Lemma width_mask_mono : forall output hs cs cn finish y block k k' p,
 k<=k' -> width_written output hs cs cn finish y block k p=true ->
 width_written output hs cs cn finish y block k' p=true.
Proof.
 intros;unfold width_written in *;repeat rewrite Bool.andb_true_iff in *;
 repeat rewrite Z.leb_le in *;repeat rewrite Z.ltb_lt in *;tauto||lia.
Qed.
Lemma width_progress_full_step : forall F O OC input zero weights output h n top cn hs cs finish y block k lo hi R0 R1 R2 R3,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> k+4<=n ->
 4*((n+1)/2)<=hs -> 0<=y<finish -> finish*hs<=cs ->
 reg_observes R0 (fun j=>raw_A F input zero weights h n top y (k/2) block j) ->
 reg_observes R1 (fun j=>raw_A F input zero weights h n top (y+1) (k/2) block j) ->
 reg_observes R2 (fun j=>raw_A F input zero weights h n top y (k/2+1) block j) ->
 reg_observes R3 (fun j=>raw_A F input zero weights h n top (y+1) (k/2+1) block j) ->
 width_progress F O OC input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi) ->
 width_progress F O (width_store_tile OC output hs cs cn finish y block k lo hi R0 R1 R2 R3)
 input zero weights output h n top cn hs cs finish y block (k+4) (bits32 lo) (bits32 hi).
Proof.
 intros F O OC input zero weights output h n top cn hs cs finish y block k lo hi R0 R1 R2 R3
 Hhs Hcs HB HC HK HE HN HH HY HCS HO0 HO1 HO2 HO3 HP.
 assert (HS:state_related OC (width_state F O input zero weights output h n top cn hs cs finish y block k (bits32 lo) (bits32 hi))).
 { destruct HP as [[HZ HO]|[_ [HS HF]]];[subst k OC;rewrite width_state_zero;apply state_related_refl|exact HS]. }
 assert (HF:forall p,width_written output hs cs cn finish y block k p=false ->OC p=O p).
 { destruct HP as [[HZ HO]|[_ [HS' HF]]];[subst OC;reflexivity|exact HF]. }
 right;split;[lia|];split.
 - exact (width_store_related F O OC input zero weights output h n top cn hs cs finish y block k lo hi R0 R1 R2 R3
 Hhs Hcs HB HC HK HE HN HH HY HCS HO0 HO1 HO2 HO3 HS).
 - intros p HM;unfold width_store_tile.
 rewrite hc_write_tile_frame;[apply HF|reflexivity|reflexivity|].
 + destruct (width_written output hs cs cn finish y block k p) eqn:E;[|reflexivity].
   pose proof (width_mask_mono output hs cs cn finish y block k (k+4) p ltac:(lia) E);congruence.
 + intros ln dy j HL HD HJ Eq;subst p.
   pose proof (width_store_address_written output hs cs cn finish y block k n ln dy j
 Hhs Hcs HB HC HK HE HN HH HY HCS HL HD HJ);congruence.
Qed.
Print Assumptions width_zero_unwritten.
Print Assumptions width_state_zero.
Print Assumptions width_mask_mono.
Print Assumptions width_progress_full_step.
