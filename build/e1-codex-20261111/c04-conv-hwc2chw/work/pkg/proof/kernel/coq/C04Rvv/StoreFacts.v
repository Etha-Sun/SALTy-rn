(* Exact output-list and progress bridges, using the pinned store semantics. *)
From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From NeonLib Require Import NeonLib NeonLibFacts.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Tile Require Import GenericTileModel GenericTileFacts GenericTileWriteValues.
From C04Rvv Require Import ActiveFacts BModel ProgressFacts.
Local Open Scope Z_scope.
Lemma active_store_tile : forall n V F input zero weights h w top lo hi c y x dy lane,
 0<=n ->
 active_eq n V(fun j=>pixel_B F input zero weights h w top (y+dy)(x+j)(c/4)lane lo hi) ->
 rv_vse_f32_list n V=hc_tile_values(b_raw F input zero weights h w top lo hi)c y x n dy lane.
Proof.
 intros n V F input zero weights h w top lo hi c y x dy lane HN HA.
 apply nth_ext with(d:=fp32_zero)(d':=fp32_zero).
 - rewrite hc_tile_values_length;apply Nat2Z.inj.
   rewrite <-Zlength_correct,Zlength_vse_f32,Z2Nat.id by lia;reflexivity.
 - intros k HK.
   assert(HKZ:0<=Z.of_nat k<n).
   { apply Nat2Z.inj_lt in HK;rewrite <-Zlength_correct,Zlength_vse_f32 in HK by lia;lia. }
   rewrite hc_tile_values_nth by(apply Nat2Z.inj_lt;rewrite Z2Nat.id by lia;lia).
   pose proof(@Znth_ngen fp32 n (fun j=>of32(Znth j V 0)) (Z.of_nat k) fp32_zero HKZ) as HR.
   change(nth (Z.to_nat(Z.of_nat k))(ngen n(fun j=>of32(Znth j V 0)))fp32_zero=of32(Znth(Z.of_nat k)V 0)) in HR.
   rewrite Nat2Z.id in HR.
   change(nth k(ngen n(fun j=>of32(Znth j V 0)))fp32_zero=
    b_raw F input zero weights h w top lo hi c lane (y+dy)(x+Z.of_nat k)).
   rewrite HR,HA by assumption;reflexivity.
Qed.
Lemma b_progress_tile_step : forall F O OC input zero weights output h n top cn hs cs start finish y c x count lo hi,
 0<=start ->start<=y<finish ->0<=c<cn ->c mod 4=0 ->0<=x ->0<=count ->x+count<=(n+1)/2 ->
 0<(n+1)/2 ->4*((n+1)/2)<=hs ->finish*hs<=cs ->
 b_progress F O OC input zero weights output h n top cn hs cs start finish y c x lo hi ->
 b_progress F O
 (hc_write_tile OC output hs cs cn finish y c x
 (hc_tile_values(b_raw F input zero weights h n top(bits32 lo)(bits32 hi))c y x count 0)
 (hc_tile_values(b_raw F input zero weights h n top(bits32 lo)(bits32 hi))c y x count 1))
 input zero weights output h n top cn hs cs start finish y c(x+count)lo hi.
Proof.
 intros;unfold b_progress in *;subst OC;unfold b_pixels.
 apply hc_tile_progress_step;assumption.
Qed.
Lemma b_progress_channel_step : forall F O OC input zero weights output h n top cn hs cs start finish y c lo hi,
 b_progress F O OC input zero weights output h n top cn hs cs start finish y c((n+1)/2)lo hi ->
 b_progress F O OC input zero weights output h n top cn hs cs start finish y(c+4)0 lo hi.
Proof.
 intros;unfold b_progress in *.
 rewrite <-(hcm_progress_next_channel (b_pixels F input zero weights h n top cn(bits32 lo)(bits32 hi)) O output hs cs cn start finish ((n+1)/2) y c);assumption.
Qed.
Lemma b_progress_row_step : forall F O OC input zero weights output h n top cn hs cs start finish y c lo hi,
 cn<=c ->
 b_progress F O OC input zero weights output h n top cn hs cs start finish y c 0 lo hi ->
 b_progress F O OC input zero weights output h n top cn hs cs start finish(y+2)0 0 lo hi.
Proof.
 intros;unfold b_progress in *.
 rewrite <-(hcm_progress_next_row (b_pixels F input zero weights h n top cn(bits32 lo)(bits32 hi)) O output hs cs cn start finish ((n+1)/2) y c H);assumption.
Qed.
Print Assumptions active_store_tile.
Print Assumptions b_progress_tile_step.
Print Assumptions b_progress_channel_step.
Print Assumptions b_progress_row_step.
