(* Exact B progress reuses the already checked generic physical tile geometry. *)
From Coq Require Import ZArith List Bool Lia Logic.FunctionalExtensionality.
From SimpleC.SL Require Import FloatLib.
From VektoRvv Require Import RvvModel.
From C04Spec Require Import Model.
From C04Tile Require Import GenericTileModel GenericTileFacts.
Local Open Scope Z_scope.
Definition b_raw F input zero weights h n top lo hi : HwcRawPixels :=
 fun cbase ln y x=>fp32_of_bits(pixel_B F input zero weights h n top y x (cbase/4) ln lo hi).
Definition b_pixels F input zero weights h n top cn lo hi :=
 hc_visible (b_raw F input zero weights h n top lo hi) cn.
Definition b_progress F O OC input zero weights output h n top cn hs cs start finish y done x lo hi :=
 OC=hc_progress (b_pixels F input zero weights h n top cn (bits32 lo) (bits32 hi))
 O output hs cs cn start finish ((n+1)/2) y done x.
Definition b_mark (q:HwcCoordinate) y done x :=
 (hc_coord_y q<?y) || ((hc_coord_y q<?y+2) && ((hc_coord_c q<?done) || ((hc_coord_c q<?done+4) && (hc_coord_x q<?x)))).
Definition b_changed output hs cs cn start finish ow y done x p :=
 match hc_decode output hs cs cn start finish ow p with
 |Some q=>b_mark q y done x|None=>false end.
Definition b_frame (O OC:OutState) output hs cs cn start finish ow y done x :=
 forall p,b_changed output hs cs cn start finish ow y done x p=false ->OC p=O p.
Lemma b_pixels_result : forall F input zero weights h n top cn lo hi c y x,
 b_pixels F input zero weights h n top cn lo hi c y x=
 fp32_of_bits(result_B F input zero weights h n top cn c y x lo hi).
Proof.
 intros;unfold b_pixels,hc_visible,b_raw,result_B,hc_effective_lane,effective_lane.
 replace (4*(c/4)/4) with (c/4) by (rewrite Z.mul_comm,Z.div_mul by lia;reflexivity).
 reflexivity.
Qed.
Lemma decode_written : forall output hs cs cn start finish ow p,
 hc_decode output hs cs cn start finish ow p=
 if written output hs cs cn start finish ow p then
 Some(hc_coordinate ((p-output)/cs) (((p-output) mod cs)/hs) ((((p-output) mod cs) mod hs)/4)) else None.
Proof. intros;unfold hc_decode,written;repeat rewrite Bool.andb_assoc;reflexivity. Qed.
Lemma b_final_named : forall F O input zero weights output h n top cn hs cs start finish lo hi,
 hc_final (b_pixels F input zero weights h n top cn lo hi) O output hs cs cn start finish ((n+1)/2)=
 named_B F O input zero weights output h n top cn hs cs start finish lo hi.
Proof.
 intros;apply functional_extensionality;intro p;unfold hc_final;rewrite decode_written.
 unfold named_B,final_state;fold(written output hs cs cn start finish ((n+1)/2) p).
 destruct(written output hs cs cn start finish ((n+1)/2) p);[apply(f_equal Some);apply b_pixels_result|reflexivity].
Qed.
Lemma b_progress_initial : forall F O input zero weights output h n top cn hs cs start finish lo hi,
 b_progress F O O input zero weights output h n top cn hs cs start finish start 0 0 lo hi.
Proof. intros;unfold b_progress;rewrite hc_progress_initial;reflexivity. Qed.
Lemma b_progress_frame : forall F O OC input zero weights output h n top cn hs cs start finish y done x lo hi,
 b_progress F O OC input zero weights output h n top cn hs cs start finish y done x lo hi ->
 b_frame O OC output hs cs cn start finish ((n+1)/2) y done x.
Proof.
 intros F O OC input zero weights output h n top cn hs cs start finish y done x lo hi HP p Hnone.
 unfold b_progress in HP;subst OC;unfold b_changed,b_mark in Hnone;unfold hc_progress.
 destruct(hc_decode output hs cs cn start finish ((n+1)/2) p);[rewrite Hnone;reflexivity|reflexivity].
Qed.
Lemma b_progress_final : forall F O OC input zero weights output h n top cn hs cs start finish y done x lo hi,
 0<hs ->0<cs ->0<(n+1)/2 ->finish<=y ->
 b_progress F O OC input zero weights output h n top cn hs cs start finish y done x lo hi ->
 OC=named_B F O input zero weights output h n top cn hs cs start finish (bits32 lo)(bits32 hi).
Proof.
 intros F O OC input zero weights output h n top cn hs cs start finish y done x lo hi Hhs Hcs HOW HY HP.
 unfold b_progress in HP;subst OC;rewrite <-b_final_named.
 apply functional_extensionality;intro p;unfold hc_progress,hc_final.
 destruct(hc_decode output hs cs cn start finish ((n+1)/2) p) as[q|]eqn:HD;[|reflexivity].
 pose proof(hc_tile_decode_bounds output hs cs cn start finish ((n+1)/2) p q Hhs Hcs HOW HD) as HQ.
 assert(HQY:(hc_coord_y q<?y)=true) by(apply Z.ltb_lt;tauto||lia).
 rewrite HQY;reflexivity.
Qed.
Print Assumptions b_pixels_result.
Print Assumptions decode_written.
Print Assumptions b_final_named.
Print Assumptions b_progress_initial.
Print Assumptions b_progress_frame.
Print Assumptions b_progress_final.
