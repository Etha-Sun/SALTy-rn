From Coq Require Import ZArith List Lia.
From AUXLib Require Import ListLib.
From SimpleC.SL Require Import FloatLib.
Require Export KernelNeonObserve.
Require Import KernelMemory VektoRvv.RvvModel ObservationFacts.
Local Open Scope Z_scope.
Lemma observed_sublist : forall lo hi X Y,
 Forall2 fp_observed X Y ->Forall2 fp_observed (sublist lo hi X) (sublist lo hi Y).
Proof.
 intros lo hi X Y H;unfold sublist.
 pose proof(Forall2_split fp_observed (Z.to_nat hi) X Y H) as [Ht _].
 exact(proj2(Forall2_split fp_observed (Z.to_nat lo) _ _ Ht)).
Qed.
Lemma reference_tile_prefix : forall width K N t zp A Ps inv lo hi,
 0<=t ->0<=width<=16 ->16*t+width<=N ->
 sublist 0 width (vgen 16 (fun j=>lane_value K (panel_at Ps t) zp j A inv lo hi))=
 sublist (16*t) (16*t+width) (reference_values K N zp A Ps inv lo hi).
Proof.
 intros width K N t zp A Ps inv lo hi Ht Hw HN.
 rewrite <-(reference_copy width K N t zp A Ps inv lo hi nil) by lia.
 rewrite app_nil_r;unfold rv_vse_f32_list.
 apply(proj2(list_eq_ext _ _ (of32 0)));split.
 - rewrite Zlength_sublist by(rewrite ?Zlength_vgen by lia;lia).
   rewrite Zlength_vgen by lia;lia.
 - intros j Hj;rewrite Zlength_sublist in Hj by(rewrite ?Zlength_vgen by lia;lia).
   rewrite Znth_sublist by(rewrite ?Zlength_vgen by lia;lia).
   rewrite !Znth_vgen by lia;rewrite Z.add_0_r.
   rewrite reference_bits_lane by lia;symmetry;apply NeonLib.NeonLib.of32_bits32.
Qed.
Print Assumptions observed_sublist.
Print Assumptions reference_tile_prefix.
