From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import Mem SeparationLogic FloatLib.
Require Export VectorModel.
Require Import ObservationFacts VektoRvv.RvvModel VektoRvv.RvvNan.
Import Snaive_C_Rules64.
Local Open Scope Z_scope.
Local Open Scope sac.
Lemma fp_observed_refl : forall x,ObservationFacts.fp_observed x x.
Proof.
 intro x;unfold ObservationFacts.fp_observed.
 destruct x as [s|s|s p Hp|s m e Hm].
 - left;apply numeric_eq_finite;reflexivity.
 - left;destruct s;reflexivity.
 - right;split;reflexivity.
 - left;apply numeric_eq_finite;reflexivity.
Qed.
Lemma output_related_refl : forall O,output_related O O.
Proof.
 intro O;induction O as [|[x|] O IH];constructor;try assumption;cbn [cell_related];auto using fp_observed_refl.
Qed.
Lemma output_ref_start : forall cb n N stride V O,
 FloatArray.mixed_full cb n O |-- output_ref cb n (written_prefix 0 N stride V O).
Proof.
 intros;unfold written_prefix;cbn [Z.to_nat output_prefix].
 unfold output_ref;Exists O;entailer!;apply output_related_refl.
Qed.
Lemma reference_length : forall K N zp A Ps inv lo hi,
 0<=N ->Zlength(reference_values K N zp A Ps inv lo hi)=N.
Proof. intros;unfold reference_values;apply Zlength_vgen;assumption. Qed.
Lemma reference_copy : forall width K N tile zp A Ps inv lo hi Tail,
 0<=tile ->0<=width ->16*tile+width<=N ->
 rv_vse_f32_list width (app(reference_bits width K N tile zp A Ps inv lo hi) Tail)=
 sublist (16*tile) (16*tile+width) (reference_values K N zp A Ps inv lo hi).
Proof.
 intros width K N tile zp A Ps inv lo hi Tail Ht Hw Hn.
 assert (HL:Zlength(sublist (16*tile) (16*tile+width) (reference_values K N zp A Ps inv lo hi))=width).
 { rewrite Zlength_sublist by (rewrite ?reference_length by lia;lia). lia. }
 unfold reference_bits,rv_vse_f32_list,rv_vle_f32_list.
 apply (proj2(list_eq_ext _ _ (of32 0)));split.
 - rewrite Zlength_vgen by lia;lia.
 - intros j Hj;rewrite Zlength_vgen in Hj by lia.
   rewrite Znth_vgen by lia.
   rewrite app_Znth1 by (rewrite Zlength_vgen by lia;lia).
   rewrite Znth_vgen by lia;apply of32_bits32.
Qed.
Lemma written_prefix_step : forall t N stride V O,
 0<=t ->written_prefix (t+1) N stride V O=
 overlay (output_extent N stride) (t*(stride/4)) (Z.min 16 (N-16*t))
 (written_prefix t N stride V O) (sublist (16*t) (16*t+Z.min 16 (N-16*t)) V).
Proof.
 intros;unfold written_prefix.
 replace (Z.to_nat(t+1)) with (S(Z.to_nat t)) by lia.
 cbn [output_prefix]. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Lemma close_reference_window : forall cb N stride t width K zp A Ps inv lo hi O Old Tail,
 0<N ->tile_width_ok N t width ->
 0<=t*(stride/4) ->t*(stride/4)+width<=output_extent N stride ->
 output_related Old (written_prefix t N stride (reference_values K N zp A Ps inv lo hi) O) ->
 output_frame cb (output_extent N stride) (t*(stride/4)) width Old **
 FloatArray.full (cb+4*(t*(stride/4))) width
 (rv_vse_f32_list width (app(reference_bits width K N t zp A Ps inv lo hi) Tail)) |--
 output_ref cb (output_extent N stride) (written_prefix (t+1) N stride (reference_values K N zp A Ps inv lo hi) O).
Proof.
 intros cb N stride t width K zp A Ps inv lo hi O Old Tail HN [Ht HE] Ho Hb HR.
 assert (Hremain:0<=N-16*t).
 { unfold panel_count in Ht.
   pose proof (Z.div_mod (N+15) 16 ltac:(lia)).
   pose proof (Z.mod_pos_bound (N+15) 16 ltac:(lia));nia. }
 assert (Hw:0<=width /\ width<=16 /\ width<=N-16*t).
 { subst width;unfold panel_count in Ht;split;[apply Z.min_glb;lia|split;[apply Z.le_min_l|apply Z.le_min_r]]. }
 rewrite reference_copy by lia.
 sep_apply(close_output_window cb (output_extent N stride) (t*(stride/4)) width Old (sublist (16*t) (16*t+width) (reference_values K N zp A Ps inv lo hi)));try lia.
 unfold output_ref;Exists (overlay (output_extent N stride) (t*(stride/4)) width Old (sublist (16*t) (16*t+width) (reference_values K N zp A Ps inv lo hi))).
 entailer!.
 rewrite written_prefix_step by lia;rewrite <-HE.
 apply overlay_related;[assumption|].
 induction (sublist (16*t) (16*t+width) (reference_values K N zp A Ps inv lo hi));constructor;auto using fp_observed_refl.
Qed.
Print Assumptions reference_copy.
Print Assumptions close_reference_window.
