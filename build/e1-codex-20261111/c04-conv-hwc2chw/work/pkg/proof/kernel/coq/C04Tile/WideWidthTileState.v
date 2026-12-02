(* A channel-relative view of the width state. *)
From Coq Require Import ZArith List Bool Lia Logic.FunctionalExtensionality.
From SimpleC.SL Require Import FloatLib.
From NeonLib Require Import NeonLib.
From C04Spec Require Import Model.
From C04Width Require Import WidthModel.
From C04Tile Require Import GenericTileModel.
Local Open Scope Z_scope.
Definition tile_mask output hs cs cn start finish ow y c x p :=
 let d:=p-output in let cc:=d/cs in let r:=d mod cs in let yy:=r/hs in let b:=r mod hs in
 ((0<=?d) && ((0<=?cc) && ((cc<?cn) && ((start<=?yy) && ((yy<?finish) && ((0<=?b) && ((b mod 4=?0) && (b<?4*ow)))))))) &&
 ((yy<?y) || ((yy<?y+2) && ((cc<?c) || ((cc<?c+4) && (b/4<?x))))).
Lemma progress_mask : forall R O output hs cs cn start finish ow y c x p,
 hc_progress R O output hs cs cn start finish ow y c x p=
 if tile_mask output hs cs cn start finish ow y c x p
 then Some (R ((p-output)/cs) (((p-output) mod cs)/hs) ((((p-output) mod cs) mod hs)/4)) else O p.
Proof.
 intros;unfold hc_progress,hc_decode,tile_mask.
 match goal with |- context[match (if ?v then _ else _) with _=>_ end] => destruct v end;reflexivity.
Qed.

Lemma shifted_channel_coordinate : forall d cs B,0<cs ->
 (d+(-4*B)*cs)/cs=d/cs-4*B /\ (d+(-4*B)*cs) mod cs=d mod cs.
Proof. intros;rewrite Z.div_add,Z.mod_add by lia;split;[ring|reflexivity]. Qed.
Lemma width_tile_mask : forall output hs cs cn finish y block k n p,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> k<=2*((n+1)/2) ->
 4*((n+1)/2)<=hs -> 0<=y ->
 tile_mask (output+4*block*cs) hs cs (cn-4*block) y finish ((n+1)/2) y 0 (k/2) p=
 width_written output hs cs cn finish y block k p.
Proof.
 intros output hs cs cn finish y block k n p Hhs Hcs HB HC HK HE HN HH HY.
 unfold tile_mask,width_written.
 replace (p-(output+4*block*cs)) with ((p-output)+(-4*block)*cs) by ring.
 destruct (shifted_channel_coordinate (p-output) cs block Hcs) as [HD HR].
 rewrite HD,HR.
 pose proof (Z.div_mod (p-output) cs ltac:(lia)) as HDC.
 pose proof (Z.mod_pos_bound (p-output) cs Hcs) as HRC.
 pose proof (Z.mod_pos_bound ((p-output) mod cs) hs Hhs) as HBC.
 pose proof (Z.div_mod ((p-output) mod cs mod hs) 4 ltac:(lia)) as HB4.
 pose proof (Z.mod_pos_bound ((p-output) mod cs mod hs) 4 ltac:(lia)) as HR4.
 pose proof (Z.div_mod (n+1) 2 ltac:(lia)) as HN2.
 pose proof (Z.mod_pos_bound (n+1) 2 ltac:(lia)) as HNR.
 apply Bool.eq_true_iff_eq.
 repeat rewrite Bool.andb_true_iff;repeat rewrite Bool.orb_true_iff.
 repeat rewrite Z.leb_le;repeat rewrite Z.ltb_lt;repeat rewrite Z.eqb_eq.
 rewrite Z.min_glb_lt_iff.
 intuition nia.
Qed.
Print Assumptions progress_mask.
Print Assumptions shifted_channel_coordinate.
Print Assumptions width_tile_mask.
Definition width_tile_raw F input zero weights h n top block lo hi : HwcRawPixels :=
 fun _ ln yy xx=>fp32_of_bits (pixel_A F input zero weights h n top yy xx block ln lo hi).
Lemma channel_relative_pixel : forall F input zero weights h n top cn c y x block lo hi,
 0<=block -> 4*block<=c<4*block+4 -> c<cn ->
 result_A F input zero weights h n top cn c y x lo hi=
 pixel_A F input zero weights h n top y x block (hc_effective_lane (cn-4*block) (c-4*block)) lo hi.
Proof.
 intros F input zero weights h n top cn c y x block lo hi HB HC Hcn.
 assert (HD:c/4=block) by (symmetry;apply Z.div_unique with (r:=c-4*block);lia).
 unfold result_A;rewrite HD;unfold effective_lane,hc_effective_lane.
 assert (HMcn:(cn-4*block) mod 4=cn mod 4).
 { replace (cn-4*block) with (cn+(-block)*4) by ring;apply Z.mod_add;lia. }
 assert (HMc:(c-4*block) mod 4=c mod 4).
 { replace (c-4*block) with (c+(-block)*4) by ring;apply Z.mod_add;lia. }
 assert (HE:(c-4*block=?cn-4*block-1)=(c=?cn-1)).
 { apply Bool.eq_true_iff_eq;repeat rewrite Z.eqb_eq;lia. }
 rewrite HMcn,HMc,HE;reflexivity.
Qed.
Lemma width_state_tile : forall F O input zero weights output h n top cn hs cs finish y block k lo hi,
 0<hs -> 0<cs -> 0<=block -> 4*block<cn -> 0<=k -> 2*(k/2)=k -> k<=2*((n+1)/2) ->
 4*((n+1)/2)<=hs -> 0<=y ->
 hc_progress (hc_visible (width_tile_raw F input zero weights h n top block lo hi) (cn-4*block))
 O (output+4*block*cs) hs cs (cn-4*block) y finish ((n+1)/2) y 0 (k/2)=
 width_state F O input zero weights output h n top cn hs cs finish y block k lo hi.
Proof.
 intros F O input zero weights output h n top cn hs cs finish y block k lo hi Hhs Hcs HB HC HK HE HN HH HY.
 apply functional_extensionality;intro p;rewrite progress_mask.
 rewrite width_tile_mask by assumption.
 unfold width_state.
 destruct (width_written output hs cs cn finish y block k p) eqn:HW;[|reflexivity].
 replace (p-(output+4*block*cs)) with ((p-output)+(-4*block)*cs) by ring.
 destruct (shifted_channel_coordinate (p-output) cs block Hcs) as [HD HR];rewrite HD,HR.
 unfold hc_visible,width_tile_raw.
 apply (f_equal (fun v=>Some (fp32_of_bits v))).
 symmetry;apply channel_relative_pixel;[exact HB| |].
 all: unfold width_written in HW;repeat rewrite Bool.andb_true_iff in HW;
 repeat rewrite Z.leb_le in HW;repeat rewrite Z.ltb_lt in HW;tauto.
Qed.
Print Assumptions channel_relative_pixel.
Print Assumptions width_state_tile.
