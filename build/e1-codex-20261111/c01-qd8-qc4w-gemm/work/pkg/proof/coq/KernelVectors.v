From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
Require Export KernelLayout.
Require Import VektoRvv.RvvModel VektoRvv.RvvNan ClampBridge PipelineBridge.
Local Open Scope Z_scope.
Lemma Znth_app_vgen : forall {A:Type} vl (g:Z->A) T j d,
 0<=j<vl ->Znth j (app(vgen vl g) T) d=g j.
Proof.
 intros;rewrite app_Znth1 by (rewrite Zlength_vgen;lia).
 apply Znth_vgen;lia.
Qed.
Lemma reference_bits_lane : forall width K N tile zp A Ps inv lo hi j,
 0<=tile ->0<=width<=16 ->16*tile+width<=N ->0<=j<width ->
 Znth j (reference_bits width K N tile zp A Ps inv lo hi) 0=
 bits32(lane_value K (panel_at Ps tile) zp j A inv lo hi).
Proof.
 intros width K N tile zp A Ps inv lo hi j Ht Hw HN Hj.
 unfold reference_bits,rv_vle_f32_list.
 rewrite Znth_vgen by lia.
 rewrite Znth_sublist by (rewrite ?reference_length by lia;lia).
 unfold reference_values;rewrite Znth_vgen by lia.
 assert (HD:(j+16*tile)/16=tile).
 { replace (j+16*tile) with (j+tile*16) by ring.
   rewrite Z.div_add by lia;rewrite Z.div_small by lia;lia. }
 assert (HM:(j+16*tile) mod 16=j).
 { replace (j+16*tile) with (j+tile*16) by ring.
   rewrite Z.mod_add by lia;apply Z.mod_small;lia. }
 rewrite HD,HM;reflexivity.
Qed.
Lemma lane_value_bits : forall K p zp j A inv lo hi,
 bits32(lane_value K p zp j A inv lo hi)=
 rvv_pipeline (acc_prefix (rounded_depth K) p zp j A) (bits32 inv)
 (bits32(Znth j (scales p) (of32 0))) (bits32(Znth j (biases p) (of32 0)))
 (bits32 lo) (bits32 hi).
Proof.
 intros;unfold lane_value,rvv_pipeline.
 rewrite bits32_of32;[reflexivity|].
 apply fixed_clamp_range;try apply bits32_range.
Qed.
Print Assumptions reference_bits_lane.
Print Assumptions lane_value_bits.
